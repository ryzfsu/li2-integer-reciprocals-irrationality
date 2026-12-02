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
def q11EdgeS004G036082P06U : Rat := ((2340232653689367 : Rat) / 3264803286055625)
def q11EdgeS004G036082P06LogArgument : Rat := ((16486969019371149587639028860689 : Rat) / 10658940496639607161570594140625)
def q11EdgeS004G036082P06AtanArgument : Rat := ((2340232653689367 : Rat) / 3318174218750000)
theorem q11EdgeS004G036082P06U_exact : q11EdgeS004G036082X - pinnedEdge 6 = q11EdgeS004G036082P06U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (32 : Int) * 3264803286055625) * (3264803286055625 : Int) = (2340232653689367 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 6) = N3.frac (2340232653689367) (3264803286055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P06U = N3.frac (2340232653689367) (3264803286055625) := rfl
  have hInt9 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2340232653689367 : Int) * 3264803286055625 = (2340232653689367 : Int) * 3264803286055625 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 6) = q11EdgeS004G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P06LogArgument_exact : q11EdgeS004G036082P06U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P06LogArgument := by
  have hBridge1 : q11EdgeS004G036082P06U = N3.frac (2340232653689367) (3264803286055625) := rfl
  have hInt2 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2340232653689367 : Int) * (2340232653689367 : Int) * (10658940496639607161570594140625 : Int) = (5476688873393976736076528860689 : Int) * 3264803286055625 * 3264803286055625 := rfl
  have hBridge6 : (q11EdgeS004G036082P06U * q11EdgeS004G036082P06U) = N3.frac (5476688873393976736076528860689) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06U ^ 2) = (q11EdgeS004G036082P06U * q11EdgeS004G036082P06U) := pow_two q11EdgeS004G036082P06U
  have hBridge8 : (q11EdgeS004G036082P06U ^ 2) = N3.frac (5476688873393976736076528860689) (10658940496639607161570594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5476688873393976736076528860689 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 10658940496639607161570594140625) * (10658940496639607161570594140625 : Int) = (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P06U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P06LogArgument = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := rfl
  have hInt23 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 = (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 := rfl
  have hBridge26 : ((q11EdgeS004G036082P06U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P06AtanArgument_exact : q11EdgeS004G036082P06U / q11EdgeS004G036082Y = q11EdgeS004G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P06U = N3.frac (2340232653689367) (3264803286055625) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2340232653689367 : Int) * 5223685257689 * (3318174218750000 : Int) = (2340232653689367 : Int) * 3264803286055625 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P06U / q11EdgeS004G036082Y) = N3.frac (2340232653689367) (3318174218750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P06AtanArgument = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hInt10 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2340232653689367 : Int) * 3318174218750000 = (2340232653689367 : Int) * 3318174218750000 := rfl
  have hBridge13 : (q11EdgeS004G036082P06U / q11EdgeS004G036082Y) = q11EdgeS004G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P06LogK : Int := 1
def q11EdgeS004G036082P06LogDown : Rat := ((850347844107 : Rat) / 1099511627776)
def q11EdgeS004G036082P06LogUp : Rat := ((212586961027 : Rat) / 274877906944)
def q11EdgeS004G036082P06LogY : Rat := ((-249163783669 : Rat) / 1949859471883)
theorem q11EdgeS004G036082P06LogK_exact : logRed q11EdgeS004G036082P06LogArgument = q11EdgeS004G036082P06LogK := by
  have hBridge1 : q11EdgeS004G036082P06LogArgument = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := rfl
  have hInt2 : (10658940496639607161570594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2083013543480179238699564833916 : Int) * 16486969019371149587639028860689 + (3221950602793519102402022129325 : Int) * 10658940496639607161570594140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P06LogArgument.num = (16486969019371149587639028860689 : Int) ∧ q11EdgeS004G036082P06LogArgument.den = (10658940496639607161570594140625 : Nat) := N3.canonical hInt2 (-2083013543480179238699564833916) (3221950602793519102402022129325) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 103 ≤ 16486969019371149587639028860689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16486969019371149587639028860689 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16486969019371149587639028860689 = 103 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 10658940496639607161570594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10658940496639607161570594140625 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10658940496639607161570594140625 = 103 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16486969019371149587639028860689 : Int) * 1 * (10658940496639607161570594140625 : Int) = (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P06LogArgument / pow2z (0 : Int)) = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt41 : (4 : Int) * 10658940496639607161570594140625 < (16486969019371149587639028860689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6825145071555020116634710019566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (103 : Int) - 103 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16486969019371149587639028860689 : Int) - (Nat.log2 10658940496639607161570594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G036082P06LogDown_exact : rdn (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK) = q11EdgeS004G036082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogArgument = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21317880993279214323141188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16486969019371149587639028860689 : Int) * 1 * (21317880993279214323141188281250 : Int) = (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK) = N3.frac (16486969019371149587639028860689) (21317880993279214323141188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21317880993279214323141188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (850347844107 : Int) * 21317880993279214323141188281250 ≤ (16486969019371149587639028860689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16683503019475096188894855803914 rfl
  have hInt18 : (16486969019371149587639028860689 : Int) * 1099511627776 < ((850347844107 : Int)+1) * 21317880993279214323141188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4634377973804118134246332477335 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK)) = N3.frac (850347844107) 1099511627776 := root129_rdn_cert (850347844107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P06LogDown = N3.frac (850347844107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850347844107 : Int) * 1099511627776 = (850347844107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK)) = q11EdgeS004G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P06LogUp_exact : rup (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK) = q11EdgeS004G036082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogArgument = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := rfl
  have hInt10 : (10658940496639607161570594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21317880993279214323141188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16486969019371149587639028860689 : Int) * 1 * (21317880993279214323141188281250 : Int) = (16486969019371149587639028860689 : Int) * 10658940496639607161570594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK) = N3.frac (16486969019371149587639028860689) (21317880993279214323141188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21317880993279214323141188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((850347844108 : Int)-1) * 21317880993279214323141188281250 < (16486969019371149587639028860689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16683503019475096188894855803913 rfl
  have hInt18 : (16486969019371149587639028860689 : Int) * 1099511627776 ≤ (850347844108 : Int) * 21317880993279214323141188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4634377973804118134246332477336 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK)) = N3.frac (850347844108) 1099511627776 := root129_rup_cert (850347844108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P06LogUp = N3.frac (212586961027) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850347844108 : Int) * 274877906944 = (212586961027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P06LogArgument / pow2z q11EdgeS004G036082P06LogK)) = q11EdgeS004G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P06LogY_exact : logCoordinate q11EdgeS004G036082P06LogDown = q11EdgeS004G036082P06LogY := by
  have hBridge1 : q11EdgeS004G036082P06LogDown = N3.frac (850347844107) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((850347844107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-249163783669 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P06LogDown - (1 : Rat)) = N3.frac (-249163783669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((850347844107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1949859471883 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P06LogDown + (1 : Rat)) = N3.frac (1949859471883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-249163783669 : Int) * 1099511627776 * (1949859471883 : Int) = (-249163783669 : Int) * 1099511627776 * (1949859471883 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P06LogDown - (1 : Rat)) / (q11EdgeS004G036082P06LogDown + (1 : Rat))) = N3.frac (-249163783669) (1949859471883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P06LogDown = ((q11EdgeS004G036082P06LogDown - (1 : Rat)) / (q11EdgeS004G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P06LogDown = N3.frac (-249163783669) (1949859471883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt23 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-249163783669 : Int) * 1949859471883 = (-249163783669 : Int) * 1949859471883 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P06LogDown = q11EdgeS004G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P06LogH0 : Rat := ((2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772 : Rat) / 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785)
def q11EdgeS004G036082P06LogH1 : Rat := ((243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467 : Rat) / 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065)
def q11EdgeS004G036082P06LogH2 : Rat := ((38534852417919662783527521739020406644323524325419032314920653519285810474592 : Rat) / 190424627157669436014866463707372865741150842678350770653631903413340990969585)
def q11EdgeS004G036082P06LogH3 : Rat := ((1449446546833724099932967110037396466826050603961535 : Rat) / 10017203223844467088563313308190786146326601120991653)
def q11EdgeS004G036082P06LogH4 : Rat := ((42380214880840638423136628 : Rat) / 376393244049093315089003211)
def q11EdgeS004G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P06LogP1 : Rat := ((62082591092252231101561 : Rat) / 3801951960091851667565689)
def q11EdgeS004G036082P06LogP2 : Rat := ((3854248116727796073141856192317818675496636721 : Rat) / 14454838706846272855069716173435477844627130044721)
def q11EdgeS004G036082P06LogP3 : Rat := ((239281709798895009927400843411851589049863310041443864010888473021481 : Rat) / 54956602354305753539644001069948879001775134972107004517642684967775177769)
def q11EdgeS004G036082P06LogP4 : Rat := ((14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841 : Rat) / 208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841)
def q11EdgeS004G036082P06LogP5 : Rat := ((922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801 : Rat) / 794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449)
def q11EdgeS004G036082P06LogP6 : Rat := ((57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361 : Rat) / 3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361)
theorem q11EdgeS004G036082P06LogH6_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 6 0 = q11EdgeS004G036082P06LogH6 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P06LogH5_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 5 1 = q11EdgeS004G036082P06LogH5 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3801951960091851667565689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH6)) = q11EdgeS004G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 5 0 q11EdgeS004G036082P06LogH6 q11EdgeS004G036082P06LogH5 q11EdgeS004G036082P06LogH6_exact hBridge32
theorem q11EdgeS004G036082P06LogH4_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 4 2 = q11EdgeS004G036082P06LogH4 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH4 = N3.frac (42380214880840638423136628) (376393244049093315089003211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41821471561010368343222579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (1 : Int) * (41821471561010368343222579 : Int) = (62082591092252231101561 : Int) * 3801951960091851667565689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH5) = N3.frac (62082591092252231101561) (41821471561010368343222579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41821471561010368343222579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376393244049093315089003211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41821471561010368343222579 + (62082591092252231101561 : Int) * 9) * (376393244049093315089003211 : Int) = (42380214880840638423136628 : Int) * 9 * 41821471561010368343222579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH5)) = N3.frac (42380214880840638423136628) (376393244049093315089003211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376393244049093315089003211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376393244049093315089003211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42380214880840638423136628 : Int) * 376393244049093315089003211 = (42380214880840638423136628 : Int) * 376393244049093315089003211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH5)) = q11EdgeS004G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 4 1 q11EdgeS004G036082P06LogH5 q11EdgeS004G036082P06LogH4 q11EdgeS004G036082P06LogH5_exact hBridge32
theorem q11EdgeS004G036082P06LogH3_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 3 3 = q11EdgeS004G036082P06LogH3 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH3 = N3.frac (1449446546833724099932967110037396466826050603961535) (10017203223844467088563313308190786146326601120991653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH4 = N3.frac (42380214880840638423136628) (376393244049093315089003211) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376393244049093315089003211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1431029031977781012651901901170112306618085874427379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (42380214880840638423136628 : Int) * (1431029031977781012651901901170112306618085874427379 : Int) = (2631073550849012468723601266754880029709247076308 : Int) * 3801951960091851667565689 * 376393244049093315089003211 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH4) = N3.frac (2631073550849012468723601266754880029709247076308) (1431029031977781012651901901170112306618085874427379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1431029031977781012651901901170112306618085874427379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10017203223844467088563313308190786146326601120991653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1431029031977781012651901901170112306618085874427379 + (2631073550849012468723601266754880029709247076308 : Int) * 7) * (10017203223844467088563313308190786146326601120991653 : Int) = (1449446546833724099932967110037396466826050603961535 : Int) * 7 * 1431029031977781012651901901170112306618085874427379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH4)) = N3.frac (1449446546833724099932967110037396466826050603961535) (10017203223844467088563313308190786146326601120991653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10017203223844467088563313308190786146326601120991653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10017203223844467088563313308190786146326601120991653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1449446546833724099932967110037396466826050603961535 : Int) * 10017203223844467088563313308190786146326601120991653 = (1449446546833724099932967110037396466826050603961535 : Int) * 10017203223844467088563313308190786146326601120991653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH4)) = q11EdgeS004G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 3 2 q11EdgeS004G036082P06LogH4 q11EdgeS004G036082P06LogH3 q11EdgeS004G036082P06LogH4_exact hBridge32
theorem q11EdgeS004G036082P06LogH2_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 2 4 = q11EdgeS004G036082P06LogH2 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH2 = N3.frac (38534852417919662783527521739020406644323524325419032314920653519285810474592) (190424627157669436014866463707372865741150842678350770653631903413340990969585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH3 = N3.frac (1449446546833724099932967110037396466826050603961535) (10017203223844467088563313308190786146326601120991653) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10017203223844467088563313308190786146326601120991653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38084925431533887202973292741474573148230168535670154130726380682668198193917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (1449446546833724099932967110037396466826050603961535 : Int) * (38084925431533887202973292741474573148230168535670154130726380682668198193917 : Int) = (89985397277155116110845799509166699218671157949775636838854567323522456135 : Int) * 3801951960091851667565689 * 10017203223844467088563313308190786146326601120991653 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH3) = N3.frac (89985397277155116110845799509166699218671157949775636838854567323522456135) (38084925431533887202973292741474573148230168535670154130726380682668198193917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38084925431533887202973292741474573148230168535670154130726380682668198193917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190424627157669436014866463707372865741150842678350770653631903413340990969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38084925431533887202973292741474573148230168535670154130726380682668198193917 + (89985397277155116110845799509166699218671157949775636838854567323522456135 : Int) * 5) * (190424627157669436014866463707372865741150842678350770653631903413340990969585 : Int) = (38534852417919662783527521739020406644323524325419032314920653519285810474592 : Int) * 5 * 38084925431533887202973292741474573148230168535670154130726380682668198193917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH3)) = N3.frac (38534852417919662783527521739020406644323524325419032314920653519285810474592) (190424627157669436014866463707372865741150842678350770653631903413340990969585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190424627157669436014866463707372865741150842678350770653631903413340990969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190424627157669436014866463707372865741150842678350770653631903413340990969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38534852417919662783527521739020406644323524325419032314920653519285810474592 : Int) * 190424627157669436014866463707372865741150842678350770653631903413340990969585 = (38534852417919662783527521739020406644323524325419032314920653519285810474592 : Int) * 190424627157669436014866463707372865741150842678350770653631903413340990969585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH3)) = q11EdgeS004G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 2 3 q11EdgeS004G036082P06LogH3 q11EdgeS004G036082P06LogH2 q11EdgeS004G036082P06LogH3_exact hBridge32
theorem q11EdgeS004G036082P06LogH1_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 1 5 = q11EdgeS004G036082P06LogH1 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH1 = N3.frac (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467) (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH2 = N3.frac (38534852417919662783527521739020406644323524325419032314920653519285810474592) (190424627157669436014866463707372865741150842678350770653631903413340990969585) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190424627157669436014866463707372865741150842678350770653631903413340990969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (38534852417919662783527521739020406644323524325419032314920653519285810474592 : Int) * (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) = (2392343485461993606170132086331635448636690735176260810829819324816938799865385062868467012362038112 : Int) * 3801951960091851667565689 * 190424627157669436014866463707372865741150842678350770653631903413340990969585 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH2) = N3.frac (2392343485461993606170132086331635448636690735176260810829819324816938799865385062868467012362038112) (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 + (2392343485461993606170132086331635448636690735176260810829819324816938799865385062868467012362038112 : Int) * 3) * (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) = (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467 : Int) * 3 * 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH2)) = N3.frac (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467) (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467 : Int) * 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 = (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467 : Int) * 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH2)) = q11EdgeS004G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 1 4 q11EdgeS004G036082P06LogH2 q11EdgeS004G036082P06LogH1 q11EdgeS004G036082P06LogH2_exact hBridge32
theorem q11EdgeS004G036082P06LogH0_exact : hsum (q11EdgeS004G036082P06LogY ^ 2) 0 6 = q11EdgeS004G036082P06LogH0 := by
  have hBridge1 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt2 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge6 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge8 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P06LogH0 = N3.frac (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772) (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P06LogH1 = N3.frac (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467) (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065) := rfl
  have hInt19 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62082591092252231101561 : Int) * (243720771642749113885777687844873408921675454693062696311094298804825875399310961398394393808624894467 : Int) * (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) = (15130817006584976302820822929444260921924749929261495149307610926787853264809252751344679990699974792933490583318058783962987 : Int) * 3801951960091851667565689 * 723985284471861360838822667275625320419116291873659306500793438440026809798336729006577780388788569065 := rfl
  have hBridge23 : ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH1) = N3.frac (15130817006584976302820822929444260921924749929261495149307610926787853264809252751344679990699974792933490583318058783962987) (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 + (15130817006584976302820822929444260921924749929261495149307610926787853264809252751344679990699974792933490583318058783962987 : Int) * 1) * (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) = (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772 : Int) * 1 * 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH1)) = N3.frac (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772) (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772 : Int) * 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 = (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772 : Int) * 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P06LogY ^ 2) * q11EdgeS004G036082P06LogH1)) = q11EdgeS004G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 0 5 q11EdgeS004G036082P06LogH1 q11EdgeS004G036082P06LogH0 q11EdgeS004G036082P06LogH1_exact hBridge32
theorem q11EdgeS004G036082P06LogP0_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P06LogP0 := by
  have hBridge1 : q11EdgeS004G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P06LogP1_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P06LogP1 := by
  have hBridge1 : q11EdgeS004G036082P06LogP1 = N3.frac (62082591092252231101561) (3801951960091851667565689) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62082591092252231101561 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP0 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62082591092252231101561 : Int) * 3801951960091851667565689 = (62082591092252231101561 : Int) * 3801951960091851667565689 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP0 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 0 q11EdgeS004G036082P06LogP0 q11EdgeS004G036082P06LogP1 q11EdgeS004G036082P06LogP0_exact hBridge19
theorem q11EdgeS004G036082P06LogP2_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P06LogP2 := by
  have hBridge1 : q11EdgeS004G036082P06LogP2 = N3.frac (3854248116727796073141856192317818675496636721) (14454838706846272855069716173435477844627130044721) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP1 = N3.frac (62082591092252231101561) (3801951960091851667565689) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14454838706846272855069716173435477844627130044721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62082591092252231101561 : Int) * (62082591092252231101561 : Int) * (14454838706846272855069716173435477844627130044721 : Int) = (3854248116727796073141856192317818675496636721 : Int) * 3801951960091851667565689 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP1 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (3854248116727796073141856192317818675496636721) (14454838706846272855069716173435477844627130044721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14454838706846272855069716173435477844627130044721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14454838706846272855069716173435477844627130044721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3854248116727796073141856192317818675496636721 : Int) * 14454838706846272855069716173435477844627130044721 = (3854248116727796073141856192317818675496636721 : Int) * 14454838706846272855069716173435477844627130044721 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP1 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 1 q11EdgeS004G036082P06LogP1 q11EdgeS004G036082P06LogP2 q11EdgeS004G036082P06LogP1_exact hBridge19
theorem q11EdgeS004G036082P06LogP3_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P06LogP3 := by
  have hBridge1 : q11EdgeS004G036082P06LogP3 = N3.frac (239281709798895009927400843411851589049863310041443864010888473021481) (54956602354305753539644001069948879001775134972107004517642684967775177769) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP2 = N3.frac (3854248116727796073141856192317818675496636721) (14454838706846272855069716173435477844627130044721) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (14454838706846272855069716173435477844627130044721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54956602354305753539644001069948879001775134972107004517642684967775177769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3854248116727796073141856192317818675496636721 : Int) * (62082591092252231101561 : Int) * (54956602354305753539644001069948879001775134972107004517642684967775177769 : Int) = (239281709798895009927400843411851589049863310041443864010888473021481 : Int) * 14454838706846272855069716173435477844627130044721 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP2 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (239281709798895009927400843411851589049863310041443864010888473021481) (54956602354305753539644001069948879001775134972107004517642684967775177769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54956602354305753539644001069948879001775134972107004517642684967775177769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54956602354305753539644001069948879001775134972107004517642684967775177769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239281709798895009927400843411851589049863310041443864010888473021481 : Int) * 54956602354305753539644001069948879001775134972107004517642684967775177769 = (239281709798895009927400843411851589049863310041443864010888473021481 : Int) * 54956602354305753539644001069948879001775134972107004517642684967775177769 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP2 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 2 q11EdgeS004G036082P06LogP2 q11EdgeS004G036082P06LogP3 q11EdgeS004G036082P06LogP2_exact hBridge19
theorem q11EdgeS004G036082P06LogP4_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P06LogP4 := by
  have hBridge1 : q11EdgeS004G036082P06LogP4 = N3.frac (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841) (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP3 = N3.frac (239281709798895009927400843411851589049863310041443864010888473021481) (54956602354305753539644001069948879001775134972107004517642684967775177769) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (54956602354305753539644001069948879001775134972107004517642684967775177769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239281709798895009927400843411851589049863310041443864010888473021481 : Int) * (62082591092252231101561 : Int) * (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 : Int) = (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841 : Int) * 54956602354305753539644001069948879001775134972107004517642684967775177769 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP3 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841) (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841 : Int) * 208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 = (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841 : Int) * 208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP3 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 3 q11EdgeS004G036082P06LogP3 q11EdgeS004G036082P06LogP4 q11EdgeS004G036082P06LogP3_exact hBridge19
theorem q11EdgeS004G036082P06LogP5_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P06LogP5 := by
  have hBridge1 : q11EdgeS004G036082P06LogP5 = N3.frac (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801) (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP4 = N3.frac (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841) (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14855228545299762744008081984048478694944460471705272290708675164591289338495777382645631841 : Int) * (62082591092252231101561 : Int) * (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 : Int) = (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801 : Int) * 208942362040941229679313901089646557119514081348819424675553661887453624761424741416039763459967841 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP4 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801) (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801 : Int) * 794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 = (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801 : Int) * 794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP4 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 4 q11EdgeS004G036082P06LogP4 q11EdgeS004G036082P06LogP5 q11EdgeS004G036082P06LogP4_exact hBridge19
theorem q11EdgeS004G036082P06LogP6_exact : (q11EdgeS004G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P06LogP6 := by
  have hBridge1 : q11EdgeS004G036082P06LogP6 = N3.frac (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361) (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361) := rfl
  have hBridge2 : q11EdgeS004G036082P06LogP5 = N3.frac (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801) (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449) := rfl
  have hBridge3 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hInt4 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge8 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge10 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge9.trans hBridge8
  have hInt11 : (794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (922251079359798119660790997704766876094034093327087936511077873642393712268996305507644843656749897495760286403801 : Int) * (62082591092252231101561 : Int) * (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 : Int) = (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361 : Int) * 794388822907777812802652027738680724055207069937482613183537082700744457588409585278186647456333907985900211714146695007449 * 3801951960091851667565689 := rfl
  have hBridge15 : (q11EdgeS004G036082P06LogP5 * (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361) (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361 : Int) * 3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 = (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361 : Int) * 3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 := rfl
  have hBridge19 : (q11EdgeS004G036082P06LogP5 * (q11EdgeS004G036082P06LogY ^ 2)) = q11EdgeS004G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06LogY ^ 2) 5 q11EdgeS004G036082P06LogP5 q11EdgeS004G036082P06LogP6 q11EdgeS004G036082P06LogP5_exact hBridge19
def q11EdgeS004G036082P06LogPositive : QI := ⟨((479575404219 : Rat) / 1099511627776), ((59946925529 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082P06LogPositive_exact : logPos q11EdgeS004G036082P06LogArgument q11EdgeS004G036082P06LogK = q11EdgeS004G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P06LogArgument q11EdgeS004G036082P06LogK q11EdgeS004G036082P06LogDown q11EdgeS004G036082P06LogUp q11EdgeS004G036082P06LogY q11EdgeS004G036082P06LogH0 q11EdgeS004G036082P06LogP6 q11EdgeS004G036082P06LogPositive
    q11EdgeS004G036082P06LogDown_exact q11EdgeS004G036082P06LogUp_exact q11EdgeS004G036082P06LogY_exact q11EdgeS004G036082P06LogH0_exact q11EdgeS004G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06LogDown = N3.frac (850347844107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P06LogUp = N3.frac (212586961027) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P06LogY = N3.frac (-249163783669) (1949859471883) := rfl
  have hBridge7 : q11EdgeS004G036082P06LogH0 = N3.frac (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772) (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785) := rfl
  have hBridge8 : q11EdgeS004G036082P06LogP6 = N3.frac (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361) (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (850347844107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850347844106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1949859471883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949859471882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-249163783669 : Int) * 1 < (0 : Int) * 1949859471883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249163783668 rfl
  have hBridge16 : q11EdgeS004G036082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P06LogY) = N3.frac (249163783669) (1949859471883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-249163783669) (1949859471883))
  have hInt18 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-249163783669 : Int) * (2767688088382035097664010099043972969773217247262638749830263602484867398808648465740261413426896965964077724172836356984773772 : Int) * (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) = (-689607636116889545300320699565223744758857378187087803888804410718784111402908834643975252758607527573425918090902450017892229253513129468 : Int) * 1949859471883 * 2752557271375450121361189276114528708851292497333377254680955991558079545543839212988916733436196991171144233589518298200810785 := rfl
  have hBridge22 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0) = N3.frac (-689607636116889545300320699565223744758857378187087803888804410718784111402908834643975252758607527573425918090902450017892229253513129468) (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-689607636116889545300320699565223744758857378187087803888804410718784111402908834643975252758607527573425918090902450017892229253513129468 : Int) * (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) = (-1379215272233779090600641399130447489517714756374175607777608821437568222805817669287950505517215055146851836181804900035784458507026258936 : Int) * 1 * 5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) = N3.frac (-1379215272233779090600641399130447489517714756374175607777608821437568222805817669287950505517215055146851836181804900035784458507026258936) (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5889020450568353208411077983413649578144232160701423882107945094540142053075123045917660510737484190870761799796669292693445022174585311773773550231272330760763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249163783669 : Int) * (57255736644282608212234116366160370312743814328550469185923486027216077078016275677524291327590306442164504314478414129907519577487433361 : Int) * (5889020450568353208411077983413649578144232160701423882107945094540142053075123045917660510737484190870761799796669292693445022174585311773773550231272330760763 : Int) = (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 1949859471883 * 3020228142329284692709180168272467000551161155559373428173080047297066143958952845377596521297747648073890667861070605827326146433378697819551817361 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) = N3.frac (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509) (5889020450568353208411077983413649578144232160701423882107945094540142053075123045917660510737484190870761799796669292693445022174585311773773550231272330760763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1949859471883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-249163783669 : Int) * (-249163783669 : Int) * (3801951960091851667565689 : Int) = (62082591092252231101561 : Int) * 1949859471883 * 1949859471883 := rfl
  have hBridge37 : (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) = N3.frac (62082591092252231101561) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P06LogY ^ 2) = (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogY) := pow_two q11EdgeS004G036082P06LogY
  have hBridge39 : (q11EdgeS004G036082P06LogY ^ 2) = N3.frac (62082591092252231101561) (3801951960091851667565689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3801951960091851667565689 - (62082591092252231101561 : Int) * 1) * (3801951960091851667565689 : Int) = (3739869368999599436464128 : Int) * 1 * 3801951960091851667565689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2)) = N3.frac (3739869368999599436464128) (3801951960091851667565689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5889020450568353208411077983413649578144232160701423882107945094540142053075123045917660510737484190870761799796669292693445022174585311773773550231272330760763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3801951960091851667565689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5792857833995545863244286079542352957087284646996710251778766464191150048429975516511672768154285380338344174854532760503279960067171295896965677567428867915776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3739869368999599436464128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 3801951960091851667565689 * (5792857833995545863244286079542352957087284646996710251778766464191150048429975516511672768154285380338344174854532760503279960067171295896965677567428867915776 : Int) = (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 5889020450568353208411077983413649578144232160701423882107945094540142053075123045917660510737484190870761799796669292693445022174585311773773550231272330760763 * (3739869368999599436464128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))) = N3.frac (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509) (5792857833995545863244286079542352957087284646996710251778766464191150048429975516511672768154285380338344174854532760503279960067171295896965677567428867915776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5792857833995545863244286079542352957087284646996710251778766464191150048429975516511672768154285380338344174854532760503279960067171295896965677567428867915776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * (2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 : Int) = (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 1 * 5792857833995545863244286079542352957087284646996710251778766464191150048429975516511672768154285380338344174854532760503279960067171295896965677567428867915776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2)))) = N3.frac (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509) (2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G036082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G036082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((212586961027 : Int) * 1099511627776 - (850347844107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (850347844107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (850347844107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (850347844107 : Int) = (1 : Int) * 1099511627776 * (850347844107 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) / q11EdgeS004G036082P06LogDown) = N3.frac (1) (850347844107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1379215272233779090600641399130447489517714756374175607777608821437568222805817669287950505517215055146851836181804900035784458507026258936 : Int) * 2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 - (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155) * (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) = (-859680824997069655439770610097850117387092988738801073998663104346223237748721451455662758698510962169689293969036879845528600945222110890546936282708601440550863 : Int) * 5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 * 2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) = N3.frac (-859680824997069655439770610097850117387092988738801073998663104346223237748721451455662758698510962169689293969036879845528600945222110890546936282708601440550863) (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-859680824997069655439770610097850117387092988738801073998663104346223237748721451455662758698510962169689293969036879845528600945222110890546936282708601440550863 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) * (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Int) = (139156026919000085766027649201035999298704378851863606515874619917474329179059278207837514702780091702533501149336041588978072263292662949692912693552196901481195504655570255713 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogK : Rat) * L2.lo)) = N3.frac (139156026919000085766027649201035999298704378851863606515874619917474329179059278207837514702780091702533501149336041588978072263292662949692912693552196901481195504655570255713) (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1379215272233779090600641399130447489517714756374175607777608821437568222805817669287950505517215055146851836181804900035784458507026258936 : Int) * 2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 + (14266055979045267798292184209439354900765429627176851594589890012471610875385676948575728929840243925416893613123316722834470070981461128526257581509 : Int) * 5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155) * (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) = (-859680824964115066128176041483795171863288078918032931559884577162720591819912030333521844947301028341758330501323855599213739315474485026579761075812946427265073 : Int) * 5367099867491846686648736779017478014464223056432419159601013239357001588995814973862835535790164553080920908975678938334197826322510658155 * 2896428916997772931622143039771176478543642323498355125889383232095575024214987758255836384077142690169172087427266380251639980033585647948482838783714433957888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) = N3.frac (-859680824964115066128176041483795171863288078918032931559884577162720591819912030333521844947301028341758330501323855599213739315474485026579761075812946427265073) (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (850347844107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-859680824964115066128176041483795171863288078918032931559884577162720591819912030333521844947301028341758330501323855599213739315474485026579761075812946427265073 : Int) * 850347844107 + (1 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) * (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) = (-859680824960180940320347831979231582008466967948941031316355804431046965149575801317055573579858600878753249878571256329562431129952756107975051320013537667989553 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 * 850347844107 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) / q11EdgeS004G036082P06LogDown)) = N3.frac (-859680824960180940320347831979231582008466967948941031316355804431046965149575801317055573579858600878753249878571256329562431129952756107975051320013537667989553) (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-859680824960180940320347831979231582008466967948941031316355804431046965149575801317055573579858600878753249878571256329562431129952756107975051320013537667989553 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640) * (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Int) = (139156026922518067783808730736160869896033480032969768731586710104434251280036974414090335125107197429893419277738248326793124636820938196481178793447088182222105813378561261727 : Int) * 3345375399132427736023575210935708832717906883640600170402237633070389152968310860785491023609099807145393760978492669190644176938791423380497678795190171221360640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) / q11EdgeS004G036082P06LogDown)) + ((q11EdgeS004G036082P06LogK : Rat) * L2.hi)) = N3.frac (139156026922518067783808730736160869896033480032969768731586710104434251280036974414090335125107197429893419277738248326793124636820938196481178793447088182222105813378561261727) (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (479575404219 : Int) * 319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 ≤ (139156026919000085766027649201035999298704378851863606515874619917474329179059278207837514702780091702533501149336041588978072263292662949692912693552196901481195504655570255713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230054706607892478459615566677880617789185473744210223305416640414909439649742311618061426004187064786200811476809759193128160963443164672678969600696707962339838084529193484288 rfl
  have hInt115 : (139156026919000085766027649201035999298704378851863606515874619917474329179059278207837514702780091702533501149336041588978072263292662949692912693552196901481195504655570255713 : Int) * 1099511627776 < ((479575404219 : Int)+1) * 319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88985153081097898587310475014443909256818524405718839576266483466467699724829570704773640181678319043430398943655011046763289626575243471365685130595079301660161915470806515711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogK : Rat) * L2.lo))) = N3.frac (479575404219) 1099511627776 := root129_rdn_cert (479575404219 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((479575404232 : Int)-1) * 319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 < (139156026922518067783808730736160869896033480032969768731586710104434251280036974414090335125107197429893419277738248326793124636820938196481178793447088182222105813378561261727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269638525197181888199426456260667770850178090006968593152839271958528363962338135687932423990158499208227994756735605167197042841156842456214047419182953654374370982390138929151 rfl
  have hInt119 : (139156026922518067783808730736160869896033480032969768731586710104434251280036974414090335125107197429893419277738248326793124636820938196481178793447088182222105813378561261727 : Int) * 1099511627776 ≤ (479575404232 : Int) * 319039859688990377046926041692324527046003998149929062881683123881377139374571882322835066185865383829631210420464770239891450590018408144044654731291787264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49401334491808488847499585431656756195825908142960469728843851922848775412233746634902642195706884621403215663729165072694407748861565687830607312108833609625629017609861070848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) / q11EdgeS004G036082P06LogDown)) + ((q11EdgeS004G036082P06LogK : Rat) * L2.hi))) = N3.frac (479575404232) 1099511627776 := root129_rup_cert (479575404232 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P06LogPositive.lo = N3.frac (479575404219) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G036082P06LogPositive.hi = N3.frac (59946925529) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (479575404219 : Int) * 1099511627776 = (479575404219 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogK : Rat) * L2.lo))) = q11EdgeS004G036082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (479575404232 : Int) * 137438953472 = (59946925529 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P06LogY * q11EdgeS004G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P06LogY) * q11EdgeS004G036082P06LogP6) / ((1 : Rat) - (q11EdgeS004G036082P06LogY ^ 2))))) + ((q11EdgeS004G036082P06LogUp - q11EdgeS004G036082P06LogDown) / q11EdgeS004G036082P06LogDown)) + ((q11EdgeS004G036082P06LogK : Rat) * L2.hi))) = q11EdgeS004G036082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P06LogValue : QI := ⟨((479575404219 : Rat) / 1099511627776), ((59946925529 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082P06LogValue_exact : logI q11EdgeS004G036082P06LogArgument = q11EdgeS004G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P06LogArgument q11EdgeS004G036082P06LogK q11EdgeS004G036082P06LogPositive q11EdgeS004G036082P06LogValue q11EdgeS004G036082P06LogK_exact q11EdgeS004G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06LogArgument = N3.frac (16486969019371149587639028860689) (10658940496639607161570594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10658940496639607161570594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10658940496639607161570594140624 rfl
  have hInt7 : (0 : Int) * 10658940496639607161570594140625 < (16486969019371149587639028860689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16486969019371149587639028860688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P06LogPositive.lo = N3.frac (479575404219) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G036082P06LogPositive.hi = N3.frac (59946925529) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G036082P06LogValue.lo = N3.frac (479575404219) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G036082P06LogValue.hi = N3.frac (59946925529) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479575404219 : Int) * 1099511627776 = (479575404219 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G036082P06LogPositive.lo = q11EdgeS004G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59946925529 : Int) * 137438953472 = (59946925529 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G036082P06LogPositive.hi = q11EdgeS004G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P06AtanMagnitude : Rat := ((2340232653689367 : Rat) / 3318174218750000)
def q11EdgeS004G036082P06AtanReduced : Rat := ((2340232653689367 : Rat) / 3318174218750000)
def q11EdgeS004G036082P06AtanRatio : Rat := ((-593592041492532 : Rat) / 20293394836068101)
def q11EdgeS004G036082P06AtanDown : Rat := ((-32161270061 : Rat) / 1099511627776)
def q11EdgeS004G036082P06AtanUp : Rat := ((-8040317515 : Rat) / 274877906944)
def q11EdgeS004G036082P06AtanIndex : Nat := 3
theorem q11EdgeS004G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P06AtanArgument = q11EdgeS004G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P06AtanArgument = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt5 : (0 : Int) * 3318174218750000 ≤ (2340232653689367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340232653689367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P06AtanMagnitude = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hInt8 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340232653689367 : Int) * 3318174218750000 = (2340232653689367 : Int) * 3318174218750000 := rfl
  have hBridge11 : q11EdgeS004G036082P06AtanArgument = q11EdgeS004G036082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P06AtanMagnitude = q11EdgeS004G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P06AtanMagnitude = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2340232653689367 : Int) * 1 ≤ (1 : Int) * 3318174218750000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977941565060633 rfl
  have hBridge6 : q11EdgeS004G036082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P06AtanReduced = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hInt8 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340232653689367 : Int) * 3318174218750000 = (2340232653689367 : Int) * 3318174218750000 := rfl
  have hBridge11 : q11EdgeS004G036082P06AtanMagnitude = q11EdgeS004G036082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P06AtanIndex_exact : atIdx q11EdgeS004G036082P06AtanReduced = q11EdgeS004G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P06AtanReduced = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt12 : (1 : Int) * 3318174218750000 ≤ (2340232653689367 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15403687010764936 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt24 : (3 : Int) * 3318174218750000 ≤ (2340232653689367 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8767338573264936 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt36 : (5 : Int) * 3318174218750000 ≤ (2340232653689367 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2130990135764936 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P06AtanIndex]
theorem q11EdgeS004G036082P06AtanRatio_exact : (q11EdgeS004G036082P06AtanReduced - (q11EdgeS004G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P06AtanReduced * ((q11EdgeS004G036082P06AtanIndex : Rat) / 4)) = q11EdgeS004G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P06AtanReduced = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2340232653689367 : Int) * 4 - (3 : Int) * 3318174218750000) * (3318174218750000 : Int) = (-148398010373133 : Int) * 3318174218750000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P06AtanReduced - ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-148398010373133) (3318174218750000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2340232653689367 : Int) * (3 : Int) * (13272696875000000 : Int) = (7020697961068101 : Int) * 3318174218750000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P06AtanReduced * ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7020697961068101) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 13272696875000000 + (7020697961068101 : Int) * 1) * (13272696875000000 : Int) = (20293394836068101 : Int) * 1 * 13272696875000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P06AtanReduced * ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20293394836068101) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3318174218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20293394836068101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20293394836068101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-148398010373133 : Int) * 13272696875000000 * (20293394836068101 : Int) = (-593592041492532 : Int) * 3318174218750000 * (20293394836068101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P06AtanReduced - ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P06AtanReduced * ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-593592041492532) (20293394836068101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P06AtanRatio = N3.frac (-593592041492532) (20293394836068101) := rfl
  have hInt35 : (20293394836068101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20293394836068101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-593592041492532 : Int) * 20293394836068101 = (-593592041492532 : Int) * 20293394836068101 := rfl
  have hBridge38 : ((q11EdgeS004G036082P06AtanReduced - ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P06AtanReduced * ((q11EdgeS004G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P06AtanDown_exact : rdn q11EdgeS004G036082P06AtanRatio = q11EdgeS004G036082P06AtanDown := by
  have hBridge1 : q11EdgeS004G036082P06AtanRatio = N3.frac (-593592041492532) (20293394836068101) := rfl
  have hInt2 : 0 < (20293394836068101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32161270061 : Int) * 20293394836068101 ≤ (-593592041492532 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956227780655329 rfl
  have hInt4 : (-593592041492532 : Int) * 1099511627776 < ((-32161270061 : Int)+1) * 20293394836068101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19337167055412771 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P06AtanRatio) = N3.frac (-32161270061) 1099511627776 := root129_rdn_cert (-32161270061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32161270061 : Int) * 1099511627776 = (-32161270061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P06AtanRatio) = q11EdgeS004G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P06AtanUp_exact : rup q11EdgeS004G036082P06AtanRatio = q11EdgeS004G036082P06AtanUp := by
  have hBridge1 : q11EdgeS004G036082P06AtanRatio = N3.frac (-593592041492532) (20293394836068101) := rfl
  have hInt2 : 0 < (20293394836068101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32161270060 : Int)-1) * 20293394836068101 < (-593592041492532 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956227780655328 rfl
  have hInt4 : (-593592041492532 : Int) * 1099511627776 ≤ (-32161270060 : Int) * 20293394836068101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19337167055412772 rfl
  have hBridge5 : (rup q11EdgeS004G036082P06AtanRatio) = N3.frac (-32161270060) 1099511627776 := root129_rup_cert (-32161270060 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P06AtanUp = N3.frac (-8040317515) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32161270060 : Int) * 274877906944 = (-8040317515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P06AtanRatio) = q11EdgeS004G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P06AtanH0 : Rat := ((8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G036082P06AtanH1 : Rat := ((2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G036082P06AtanH2 : Rat := ((1223677221872266655145387974001455770917129391829647336282745916234250897693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G036082P06AtanH3 : Rat := ((144592444913470934212678253877056541924858156973615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G036082P06AtanH4 : Rat := ((13288874890133491747274447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P06AtanP1 : Rat := ((1034347291936574943721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082P06AtanP2 : Rat := ((1069874320336526193589760244827994317325841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082P06AtanP3 : Rat := ((1106621605952569558047835220119304735351039961721488349793994361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082P06AtanP4 : Rat := ((1144631061315543865171316080768780663722939597856414222425603420854293481597366357281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082P06AtanP5 : Rat := ((1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082P06AtanP6 : Rat := ((1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082P06AtanH6_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 6 0 = q11EdgeS004G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P06AtanH5_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 5 1 = q11EdgeS004G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1034347291936574943721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH6)) = q11EdgeS004G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 5 0 q11EdgeS004G036082P06AtanH6 q11EdgeS004G036082P06AtanH5 q11EdgeS004G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_616131d93e345156 : q11EdgeS004G036082P06AtanH4 = N3.frac (13288874890133491747274447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanH4_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 4 2 = q11EdgeS004G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH4 = N3.frac (13288874890133491747274447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_616131d93e345156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1034347291936574943721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1034347291936574943721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH5) = N3.frac (-1034347291936574943721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1034347291936574943721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288874890133491747274447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH5)) = N3.frac (13288874890133491747274447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288874890133491747274447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288874890133491747274447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH5)) = q11EdgeS004G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 4 1 q11EdgeS004G036082P06AtanH5 q11EdgeS004G036082P06AtanH4 q11EdgeS004G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22afda1412a85408 : q11EdgeS004G036082P06AtanH3 = N3.frac (144592444913470934212678253877056541924858156973615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanH3_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 3 3 = q11EdgeS004G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH3 = N3.frac (144592444913470934212678253877056541924858156973615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22afda1412a85408
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH4 = N3.frac (13288874890133491747274447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_616131d93e345156
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1034347291936574943721 : Int) * (13288874890133491747274447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13745311755493527069506365979353860154166397287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH4) = N3.frac (-13745311755493527069506365979353860154166397287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13745311755493527069506365979353860154166397287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144592444913470934212678253877056541924858156973615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH4)) = N3.frac (144592444913470934212678253877056541924858156973615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144592444913470934212678253877056541924858156973615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144592444913470934212678253877056541924858156973615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH4)) = q11EdgeS004G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 3 2 q11EdgeS004G036082P06AtanH4 q11EdgeS004G036082P06AtanH3 q11EdgeS004G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97ef52f354776be7 : q11EdgeS004G036082P06AtanH2 = N3.frac (1223677221872266655145387974001455770917129391829647336282745916234250897693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanH2_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 2 4 = q11EdgeS004G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH2 = N3.frac (1223677221872266655145387974001455770917129391829647336282745916234250897693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97ef52f354776be7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH3 = N3.frac (144592444913470934212678253877056541924858156973615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22afda1412a85408
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1034347291936574943721 : Int) * (144592444913470934212678253877056541924858156973615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-149558803830737051167438802677352110263389741031320339105436252306921415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH3) = N3.frac (-149558803830737051167438802677352110263389741031320339105436252306921415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-149558803830737051167438802677352110263389741031320339105436252306921415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223677221872266655145387974001455770917129391829647336282745916234250897693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH3)) = N3.frac (1223677221872266655145387974001455770917129391829647336282745916234250897693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223677221872266655145387974001455770917129391829647336282745916234250897693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223677221872266655145387974001455770917129391829647336282745916234250897693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH3)) = q11EdgeS004G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 2 3 q11EdgeS004G036082P06AtanH3 q11EdgeS004G036082P06AtanH2 q11EdgeS004G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd080eaafec5ff8c : q11EdgeS004G036082P06AtanH1 = N3.frac (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanH1_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 1 5 = q11EdgeS004G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH1 = N3.frac (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd080eaafec5ff8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH2 = N3.frac (1223677221872266655145387974001455770917129391829647336282745916234250897693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97ef52f354776be7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1034347291936574943721 : Int) * (1223677221872266655145387974001455770917129391829647336282745916234250897693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1265707220648050387986951034845880863527573021754254384477151159696500655283508814422415203735653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH2) = N3.frac (-1265707220648050387986951034845880863527573021754254384477151159696500655283508814422415203735653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1265707220648050387986951034845880863527573021754254384477151159696500655283508814422415203735653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH2)) = N3.frac (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH2)) = q11EdgeS004G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 1 4 q11EdgeS004G036082P06AtanH2 q11EdgeS004G036082P06AtanH1 q11EdgeS004G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54d2f0bf0d956502 : q11EdgeS004G036082P06AtanH0 = N3.frac (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanH0_exact : hsum (-q11EdgeS004G036082P06AtanDown ^ 2) 0 6 = q11EdgeS004G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge8 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (-1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P06AtanH0 = N3.frac (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54d2f0bf0d956502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P06AtanH1 = N3.frac (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd080eaafec5ff8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1034347291936574943721 : Int) * (2465799319268003094778263119590986811502596150300179694904355905874967282621356326462098795208009627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2550492848343908962734222812842151846699496333051916929150309090352857476515632751005596605806696021350853977895951202067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH1) = N3.frac (-2550492848343908962734222812842151846699496333051916929150309090352857476515632751005596605806696021350853977895951202067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2550492848343908962734222812842151846699496333051916929150309090352857476515632751005596605806696021350853977895951202067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH1)) = N3.frac (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P06AtanDown ^ 2)) * q11EdgeS004G036082P06AtanH1)) = q11EdgeS004G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P06AtanDown ^ 2) 0 5 q11EdgeS004G036082P06AtanH1 q11EdgeS004G036082P06AtanH0 q11EdgeS004G036082P06AtanH1_exact hBridge33
theorem q11EdgeS004G036082P06AtanP0_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cf9dfa32f6e36ca : q11EdgeS004G036082P06AtanP1 = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP1_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP1 = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cf9dfa32f6e36ca
  have hBridge2 : q11EdgeS004G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP0 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034347291936574943721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1034347291936574943721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP0 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 0 q11EdgeS004G036082P06AtanP0 q11EdgeS004G036082P06AtanP1 q11EdgeS004G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39b3c635f1d3e704 : q11EdgeS004G036082P06AtanP2 = N3.frac (1069874320336526193589760244827994317325841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP2_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP2 = N3.frac (1069874320336526193589760244827994317325841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39b3c635f1d3e704
  have hBridge2 : q11EdgeS004G036082P06AtanP1 = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cf9dfa32f6e36ca
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034347291936574943721 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1069874320336526193589760244827994317325841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP1 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1069874320336526193589760244827994317325841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1069874320336526193589760244827994317325841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1069874320336526193589760244827994317325841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP1 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 1 q11EdgeS004G036082P06AtanP1 q11EdgeS004G036082P06AtanP2 q11EdgeS004G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_637dfe9ee3346d40 : q11EdgeS004G036082P06AtanP3 = N3.frac (1106621605952569558047835220119304735351039961721488349793994361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP3_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP3 = N3.frac (1106621605952569558047835220119304735351039961721488349793994361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_637dfe9ee3346d40
  have hBridge2 : q11EdgeS004G036082P06AtanP2 = N3.frac (1069874320336526193589760244827994317325841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39b3c635f1d3e704
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1069874320336526193589760244827994317325841 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1106621605952569558047835220119304735351039961721488349793994361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP2 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1106621605952569558047835220119304735351039961721488349793994361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1106621605952569558047835220119304735351039961721488349793994361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1106621605952569558047835220119304735351039961721488349793994361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP2 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 2 q11EdgeS004G036082P06AtanP2 q11EdgeS004G036082P06AtanP3 q11EdgeS004G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c226a107fc2706ff : q11EdgeS004G036082P06AtanP4 = N3.frac (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP4_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP4 = N3.frac (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c226a107fc2706ff
  have hBridge2 : q11EdgeS004G036082P06AtanP3 = N3.frac (1106621605952569558047835220119304735351039961721488349793994361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_637dfe9ee3346d40
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1106621605952569558047835220119304735351039961721488349793994361 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP3 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP3 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 3 q11EdgeS004G036082P06AtanP3 q11EdgeS004G036082P06AtanP4 q11EdgeS004G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_352a6a555e2d1d62 : q11EdgeS004G036082P06AtanP5 = N3.frac (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP5_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP5 = N3.frac (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_352a6a555e2d1d62
  have hBridge2 : q11EdgeS004G036082P06AtanP4 = N3.frac (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c226a107fc2706ff
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1144631061315543865171316080768780663722939597856414222425603420854293481597366357281 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP4 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP4 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 4 q11EdgeS004G036082P06AtanP4 q11EdgeS004G036082P06AtanP5 q11EdgeS004G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_183e67dfe47f94bd : q11EdgeS004G036082P06AtanP6 = N3.frac (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanP6_exact : (q11EdgeS004G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P06AtanP6 = N3.frac (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_183e67dfe47f94bd
  have hBridge2 : q11EdgeS004G036082P06AtanP5 = N3.frac (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_352a6a555e2d1d62
  have hBridge3 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32161270061 : Int) * (-32161270061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034347291936574943721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P06AtanDown ^ 2) = (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanDown) := pow_two q11EdgeS004G036082P06AtanDown
  have hBridge10 : (q11EdgeS004G036082P06AtanDown ^ 2) = N3.frac (1034347291936574943721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1183946038538220464964534034793257647264527588139516638138847870008094868405269239656411021023271353582601 : Int) * (1034347291936574943721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P06AtanP5 * (q11EdgeS004G036082P06AtanDown ^ 2)) = N3.frac (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P06AtanP5 * (q11EdgeS004G036082P06AtanDown ^ 2)) = q11EdgeS004G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P06AtanDown ^ 2) 5 q11EdgeS004G036082P06AtanP5 q11EdgeS004G036082P06AtanP6 q11EdgeS004G036082P06AtanP5_exact hBridge19
def q11EdgeS004G036082P06AtanSeries : QI := ⟨((-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229 : Rat) / (45045 * 2 ^ 520)), ((-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G036082P06AtanShifted : QI := ⟨((9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P06AtanPositive : QI := ⟨((9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P06AtanValue : QI := ⟨((337692424573 : Rat) / 549755813888), ((168846212287 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9b003842ff3f180b : q11EdgeS004G036082P06AtanSeries.lo = N3.frac (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ee881c29510659e : q11EdgeS004G036082P06AtanSeries.hi = N3.frac (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanSeries_exact : atser q11EdgeS004G036082P06AtanRatio = q11EdgeS004G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P06AtanRatio q11EdgeS004G036082P06AtanDown q11EdgeS004G036082P06AtanUp q11EdgeS004G036082P06AtanH0 q11EdgeS004G036082P06AtanP6 q11EdgeS004G036082P06AtanSeries
    q11EdgeS004G036082P06AtanDown_exact q11EdgeS004G036082P06AtanUp_exact q11EdgeS004G036082P06AtanH0_exact q11EdgeS004G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06AtanDown = N3.frac (-32161270061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P06AtanUp = N3.frac (-8040317515) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P06AtanH0 = N3.frac (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54d2f0bf0d956502
  have hBridge7 : q11EdgeS004G036082P06AtanP6 = N3.frac (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_183e67dfe47f94bd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32161270061 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32161270060 rfl
  have hBridge11 : q11EdgeS004G036082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-32161270061 : Int) * (8944945334722794354195025708177593992705731075820207555029084361322991152811839106640715552509870889904053636907674113345773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-287680802590901829797832310063537376548620281231893762258362900854060421713895277026753031382552784058446667395216944082692129725802153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) = N3.frac (-287680802590901829797832310063537376548620281231893762258362900854060421713895277026753031382552784058446667395216944082692129725802153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082P06AtanDown) = N3.frac (32161270061) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32161270061) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32161270061 : Int) * (1224611378761044132309460919047354708410582008043900560169764238665027641242603903355332449529020385927781004896827023299798321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) = N3.frac (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat)) = N3.frac (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-287680802590901829797832310063537376548620281231893762258362900854060421713895277026753031382552784058446667395216944082692129725802153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) - (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat))) = N3.frac (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-287680802590901829797832310063537376548620281231893762258362900854060421713895277026753031382552784058446667395216944082692129725802153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (39385057272107499925543988242807233624852636030887560259448967686406012086033205754663590953739476888597808940952817338347553168515367581 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4521201750774804300422122455023176111207280879795522697751725726371423995458017844373055162469323525675616790345912333695627042445495097364701394702870132891899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) + (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat))) = N3.frac (-4521201750774804300422122455023176111207280879795522697751725726371423995458017844373055162469323525675616790345912333695627042445495097364701394702870132891899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8040317515 : Int) * 1099511627776 - (-32161270061 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G036082P06AtanUp - q11EdgeS004G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4521201750774804300422122455023176111207280879795522697751725726371423995458017844373055162469323525675616790345912333695627042445495097364701394702870132891899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) + (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P06AtanUp - q11EdgeS004G036082P06AtanDown)) = N3.frac (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082P06AtanSeries.lo = N3.frac (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b003842ff3f180b
  have hBridge53 : q11EdgeS004G036082P06AtanSeries.hi = N3.frac (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee881c29510659e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) - (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat))) = q11EdgeS004G036082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082P06AtanDown * q11EdgeS004G036082P06AtanH0) + (((-q11EdgeS004G036082P06AtanDown) * q11EdgeS004G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P06AtanUp - q11EdgeS004G036082P06AtanDown)) = q11EdgeS004G036082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_027ec809f2ed6141 : q11EdgeS004G036082P06AtanShifted.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_676f8b5dcf83e16b : q11EdgeS004G036082P06AtanShifted.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanShifted_exact : atanS q11EdgeS004G036082P06AtanReduced = q11EdgeS004G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P06AtanReduced q11EdgeS004G036082P06AtanRatio q11EdgeS004G036082P06AtanIndex q11EdgeS004G036082P06AtanSeries q11EdgeS004G036082P06AtanShifted
    q11EdgeS004G036082P06AtanIndex_exact q11EdgeS004G036082P06AtanRatio_exact q11EdgeS004G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P06AtanSeries.lo = N3.frac (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b003842ff3f180b
  have hBridge9 : q11EdgeS004G036082P06AtanSeries.hi = N3.frac (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee881c29510659e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4521201750774804300695060901918881085691300718318176826771954494065474788055999190439848826225533641555435475655326908533609858406298121519449938160681630228229 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P06AtanSeries.lo) = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4521201750634185136973138584960592063991247703553077094415382100880973270211692974397918820111004337263121794505017929583263281117169643300227853891248291913979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P06AtanSeries.hi) = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P06AtanShifted.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027ec809f2ed6141
  have hBridge21 : q11EdgeS004G036082P06AtanShifted.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_676f8b5dcf83e16b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P06AtanSeries.lo) = q11EdgeS004G036082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P06AtanSeries.hi) = q11EdgeS004G036082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1663b86fc28047e5 : q11EdgeS004G036082P06AtanPositive.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac671ebe8dfa3b1b : q11EdgeS004G036082P06AtanPositive.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P06AtanPositive_exact : atanP q11EdgeS004G036082P06AtanMagnitude = q11EdgeS004G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P06AtanMagnitude q11EdgeS004G036082P06AtanReduced q11EdgeS004G036082P06AtanShifted q11EdgeS004G036082P06AtanPositive
    q11EdgeS004G036082P06AtanReduced_exact q11EdgeS004G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06AtanMagnitude = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hInt5 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2340232653689367 : Int) * 1 ≤ (1 : Int) * 3318174218750000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977941565060633 rfl
  have hBridge8 : q11EdgeS004G036082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P06AtanShifted.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027ec809f2ed6141
  have hBridge10 : q11EdgeS004G036082P06AtanShifted.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_676f8b5dcf83e16b
  have hBridge11 : q11EdgeS004G036082P06AtanPositive.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1663b86fc28047e5
  have hBridge12 : q11EdgeS004G036082P06AtanPositive.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac671ebe8dfa3b1b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082P06AtanShifted.lo = q11EdgeS004G036082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082P06AtanShifted.hi = q11EdgeS004G036082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082P06AtanValue_exact : atanI q11EdgeS004G036082P06AtanArgument = q11EdgeS004G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P06AtanArgument q11EdgeS004G036082P06AtanMagnitude q11EdgeS004G036082P06AtanPositive q11EdgeS004G036082P06AtanValue
    q11EdgeS004G036082P06AtanMagnitude_exact q11EdgeS004G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06AtanArgument = N3.frac (2340232653689367) (3318174218750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3318174218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318174218749999 rfl
  have hInt7 : (0 : Int) * 3318174218750000 ≤ (2340232653689367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340232653689367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P06AtanPositive.lo = N3.frac (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1663b86fc28047e5
  have hBridge10 : q11EdgeS004G036082P06AtanPositive.hi = N3.frac (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac671ebe8dfa3b1b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (675384849146 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13722596680379286086705479338254529854493191355132725236758066024363747147627614022608734388979967933184137100444786013824179632110235806538666293125102712951779390051355459584 rfl
  have hInt13 : (9057240723911243155411757108664876986100789657131949097303704745503373581130269275345010740769820699929196740261402631230350968653867079991911965362619672667204543126855950859 : Int) * 1099511627776 < ((675384849146 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1022391312888884966768933651105390526666672741268260107469419943225287538277242509862955741902067342702031968207808326036839500000704946470052059401241479048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P06AtanPositive.lo) = N3.frac (675384849146) 1099511627776 := root129_rdn_cert (675384849146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((675384849148 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13722596725211242325932415755806145040663453180907105803626553193327718722425055204999685925341338726328587915801507930274634715385189984578060414578370406257545094519718936575 rfl
  have hInt17 : (9057240723924653643910114378167381399610705283229858110202390510744231574630730187982858298072543918153363994772006210671881456998292577604327580849161130456102887028698701301 : Int) * 1099511627776 ≤ (675384849148 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1022391268056928727541997233553775340496410915493879540600932774261315963479801327472004205540696549557581152851086409586384416725750768430657937947973785742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G036082P06AtanPositive.hi) = N3.frac (675384849148) 1099511627776 := root129_rup_cert (675384849148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P06AtanValue.lo = N3.frac (337692424573) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G036082P06AtanValue.hi = N3.frac (168846212287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (675384849146 : Int) * 549755813888 = (337692424573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P06AtanPositive.lo) = q11EdgeS004G036082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (675384849148 : Int) * 274877906944 = (168846212287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P06AtanPositive.hi) = q11EdgeS004G036082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P06 : EV := ⟨⟨((35084899471 : Rat) / 549755813888), ((70169798949 : Rat) / 1099511627776)⟩, ⟨((479575404219 : Rat) / 2199023255552), ((59946925529 : Rat) / 274877906944)⟩, ⟨((337692424573 : Rat) / 549755813888), ((168846212287 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G036082P06AtU_exact : edge q11EdgeS004G036082P06U q11EdgeS004G036082Y = q11EdgeS004G036082P06 := by
  refine q11Edge082_exact q11EdgeS004G036082P06U q11EdgeS004G036082Y q11EdgeS004G036082P06LogArgument q11EdgeS004G036082P06AtanArgument q11EdgeS004G036082P06LogValue q11EdgeS004G036082P06AtanValue q11EdgeS004G036082P06
    q11EdgeS004G036082P06LogArgument_exact q11EdgeS004G036082P06AtanArgument_exact q11EdgeS004G036082P06LogValue_exact q11EdgeS004G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P06U = N3.frac (2340232653689367) (3264803286055625) := rfl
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
  have hInt17 : 0 < (3264803286055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264803286055624 rfl
  have hInt18 : (0 : Int) * 3264803286055625 ≤ (2340232653689367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340232653689367 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P06LogValue.lo = N3.frac (479575404219) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G036082P06LogValue.hi = N3.frac (59946925529) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (479575404219 : Int) * (2199023255552 : Int) = (479575404219 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) = N3.frac (479575404219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (59946925529 : Int) * (274877906944 : Int) = (59946925529 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) = N3.frac (59946925529) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P06AtanValue.lo = N3.frac (337692424573) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G036082P06AtanValue.hi = N3.frac (168846212287) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((479575404219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1719447851333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1719447851333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2340232653689367 : Int) * (-1719447851333 : Int) * (7179378350838908012462080000 : Int) = (-4023908008005506783378876211 : Int) * 3264803286055625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4023908008005506783378876211) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (337692424573 : Int) * (179484458770972700311552 : Int) = (112052229708530757734375 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.lo) = N3.frac (112052229708530757734375) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7179378350838908012462080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4023908008005506783378876211 : Int) * 179484458770972700311552 + (112052229708530757734375 : Int) * 7179378350838908012462080000) * (7179378350838908012462080000 : Int) = (458181180335723525996123789 : Int) * 7179378350838908012462080000 * 179484458770972700311552 := rfl
  have hBridge57 : ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.lo)) = N3.frac (458181180335723525996123789) (7179378350838908012462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((59946925529 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-214930981415 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-214930981415) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (179484458770972700311552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2340232653689367 : Int) * (-214930981415 : Int) * (179484458770972700311552000 : Int) = (-100597700199377093972022861 : Int) * 3264803286055625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (-100597700199377093972022861) (179484458770972700311552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (168846212287 : Int) * (89742229385486350155776 : Int) = (56026114854431287578125 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.hi) = N3.frac (56026114854431287578125) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (179484458770972700311552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (179484458770972700311552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-100597700199377093972022861 : Int) * 89742229385486350155776 + (56026114854431287578125 : Int) * 179484458770972700311552000) * (179484458770972700311552000 : Int) = (11454529509485481184227139 : Int) * 179484458770972700311552000 * 89742229385486350155776 := rfl
  have hBridge77 : ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.hi)) = N3.frac (11454529509485481184227139) (179484458770972700311552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7179378350838908012462080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (70169798942 : Int) * 7179378350838908012462080000 ≤ (458181180335723525996123789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346663965399335110667403264 rfl
  have hInt80 : (458181180335723525996123789 : Int) * 1099511627776 < ((70169798942 : Int)+1) * 7179378350838908012462080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6832714385439572901794676735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.lo))) = N3.frac (70169798942) 1099511627776 := root129_rdn_cert (70169798942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (179484458770972700311552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((70169798949 : Int)-1) * 179484458770972700311552000 < (11454529509485481184227139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132858689849940936558116863 rfl
  have hInt84 : (11454529509485481184227139 : Int) * 1099511627776 ≤ (70169798949 : Int) * 179484458770972700311552000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46625768921031763753435136 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.hi))) = N3.frac (70169798949) 1099511627776 := root129_rup_cert (70169798949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P06.g.lo = N3.frac (35084899471) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (70169798942 : Int) * 549755813888 = (35084899471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.lo))) = q11EdgeS004G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P06.g.hi = N3.frac (70169798949) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70169798949 : Int) * 1099511627776 = (70169798949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P06AtanValue.hi))) = q11EdgeS004G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P06.l.lo = N3.frac (479575404219) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (479575404219 : Int) * 2199023255552 = (479575404219 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.lo) = q11EdgeS004G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P06.l.hi = N3.frac (59946925529) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (59946925529 : Int) * 274877906944 = (59946925529 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P06LogValue.hi) = q11EdgeS004G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P06.a.lo = N3.frac (337692424573) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (337692424573 : Int) * 549755813888 = (337692424573 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G036082P06AtanValue.lo = q11EdgeS004G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P06.a.hi = N3.frac (168846212287) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (168846212287 : Int) * 274877906944 = (168846212287 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G036082P06AtanValue.hi = q11EdgeS004G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P06_exact : edge (q11EdgeS004G036082X - pinnedEdge 6) q11EdgeS004G036082Y = q11EdgeS004G036082P06 := by
  rw [q11EdgeS004G036082P06U_exact]
  exact q11EdgeS004G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
