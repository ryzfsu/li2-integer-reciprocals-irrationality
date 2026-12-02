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
def q11EdgeS004G036082P01U : Rat := ((35045877659793061 : Rat) / 26118426288445000)
def q11EdgeS004G036082P01LogArgument : Rat := ((1932871470287721420345877343749721 : Rat) / 682172191784934858340518025000000)
def q11EdgeS004G036082P01AtanArgument : Rat := ((35045877659793061 : Rat) / 26545393750000000)
theorem q11EdgeS004G036082P01U_exact : q11EdgeS004G036082X - pinnedEdge 1 = q11EdgeS004G036082P01U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (12 : Int) * 3264803286055625) * (26118426288445000 : Int) = (35045877659793061 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 1) = N3.frac (35045877659793061) (26118426288445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P01U = N3.frac (35045877659793061) (26118426288445000) := rfl
  have hInt9 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35045877659793061 : Int) * 26118426288445000 = (35045877659793061 : Int) * 26118426288445000 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 1) = q11EdgeS004G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P01LogArgument_exact : q11EdgeS004G036082P01U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P01LogArgument := by
  have hBridge1 : q11EdgeS004G036082P01U = N3.frac (35045877659793061) (26118426288445000) := rfl
  have hInt2 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35045877659793061 : Int) * (35045877659793061 : Int) * (682172191784934858340518025000000 : Int) = (1228213540945182357845877343749721 : Int) * 26118426288445000 * 26118426288445000 := rfl
  have hBridge6 : (q11EdgeS004G036082P01U * q11EdgeS004G036082P01U) = N3.frac (1228213540945182357845877343749721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01U ^ 2) = (q11EdgeS004G036082P01U * q11EdgeS004G036082P01U) := pow_two q11EdgeS004G036082P01U
  have hBridge8 : (q11EdgeS004G036082P01U ^ 2) = N3.frac (1228213540945182357845877343749721) (682172191784934858340518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1228213540945182357845877343749721 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 682172191784934858340518025000000) * (682172191784934858340518025000000 : Int) = (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P01U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P01LogArgument = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := rfl
  have hInt23 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 = (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P01U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P01AtanArgument_exact : q11EdgeS004G036082P01U / q11EdgeS004G036082Y = q11EdgeS004G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P01U = N3.frac (35045877659793061) (26118426288445000) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35045877659793061 : Int) * 5223685257689 * (26545393750000000 : Int) = (35045877659793061 : Int) * 26118426288445000 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P01U / q11EdgeS004G036082Y) = N3.frac (35045877659793061) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P01AtanArgument = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hInt10 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35045877659793061 : Int) * 26545393750000000 = (35045877659793061 : Int) * 26545393750000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P01U / q11EdgeS004G036082Y) = q11EdgeS004G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P01LogK : Int := 2
def q11EdgeS004G036082P01LogDown : Rat := ((194710247113 : Rat) / 274877906944)
def q11EdgeS004G036082P01LogUp : Rat := ((778840988453 : Rat) / 1099511627776)
def q11EdgeS004G036082P01LogY : Rat := ((-80167659831 : Rat) / 469588154057)
theorem q11EdgeS004G036082P01LogK_exact : logRed q11EdgeS004G036082P01LogArgument = q11EdgeS004G036082P01LogK := by
  have hBridge1 : q11EdgeS004G036082P01LogArgument = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := rfl
  have hInt2 : (682172191784934858340518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (193322931747053469383893635640681 : Int) * 1932871470287721420345877343749721 + (-547762550022069334747367180717470 : Int) * 682172191784934858340518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P01LogArgument.num = (1932871470287721420345877343749721 : Int) ∧ q11EdgeS004G036082P01LogArgument.den = (682172191784934858340518025000000 : Nat) := N3.canonical hInt2 (193322931747053469383893635640681) (-547762550022069334747367180717470) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1932871470287721420345877343749721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1932871470287721420345877343749721 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1932871470287721420345877343749721 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 109 ≤ 682172191784934858340518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (682172191784934858340518025000000 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 682172191784934858340518025000000 = 109 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1932871470287721420345877343749721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P01LogArgument / pow2z (1 : Int)) = N3.frac (1932871470287721420345877343749721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1364344383569869716681036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364344383569869716681036049999999 rfl
  have hInt41 : (4 : Int) * 1364344383569869716681036050000000 < (1932871470287721420345877343749721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341236876583685394313487831249162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (110 : Int) - 109 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1932871470287721420345877343749721 : Int) - (Nat.log2 682172191784934858340518025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082P01LogArgument (1) he hBridge42
theorem q11EdgeS004G036082P01LogDown_exact : rdn (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK) = q11EdgeS004G036082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogArgument = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2728688767139739433362072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1932871470287721420345877343749721 : Int) * 1 * (2728688767139739433362072100000000 : Int) = (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK) = N3.frac (1932871470287721420345877343749721) (2728688767139739433362072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2728688767139739433362072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (778840988452 : Int) * 2728688767139739433362072100000000 ≤ (1932871470287721420345877343749721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 859080861079703186203447055850496 rfl
  have hInt18 : (1932871470287721420345877343749721 : Int) * 1099511627776 < ((778840988452 : Int)+1) * 2728688767139739433362072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1869607906060036247158625044149503 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK)) = N3.frac (778840988452) 1099511627776 := root129_rdn_cert (778840988452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P01LogDown = N3.frac (194710247113) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778840988452 : Int) * 274877906944 = (194710247113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK)) = q11EdgeS004G036082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P01LogUp_exact : rup (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK) = q11EdgeS004G036082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogArgument = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2728688767139739433362072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1932871470287721420345877343749721 : Int) * 1 * (2728688767139739433362072100000000 : Int) = (1932871470287721420345877343749721 : Int) * 682172191784934858340518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK) = N3.frac (1932871470287721420345877343749721) (2728688767139739433362072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2728688767139739433362072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((778840988453 : Int)-1) * 2728688767139739433362072100000000 < (1932871470287721420345877343749721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859080861079703186203447055850495 rfl
  have hInt18 : (1932871470287721420345877343749721 : Int) * 1099511627776 ≤ (778840988453 : Int) * 2728688767139739433362072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869607906060036247158625044149504 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK)) = N3.frac (778840988453) 1099511627776 := root129_rup_cert (778840988453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P01LogUp = N3.frac (778840988453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778840988453 : Int) * 1099511627776 = (778840988453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P01LogArgument / pow2z q11EdgeS004G036082P01LogK)) = q11EdgeS004G036082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P01LogY_exact : logCoordinate q11EdgeS004G036082P01LogDown = q11EdgeS004G036082P01LogY := by
  have hBridge1 : q11EdgeS004G036082P01LogDown = N3.frac (194710247113) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((194710247113 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80167659831 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P01LogDown - (1 : Rat)) = N3.frac (-80167659831) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((194710247113 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (469588154057 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P01LogDown + (1 : Rat)) = N3.frac (469588154057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-80167659831 : Int) * 274877906944 * (469588154057 : Int) = (-80167659831 : Int) * 274877906944 * (469588154057 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P01LogDown - (1 : Rat)) / (q11EdgeS004G036082P01LogDown + (1 : Rat))) = N3.frac (-80167659831) (469588154057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P01LogDown = ((q11EdgeS004G036082P01LogDown - (1 : Rat)) / (q11EdgeS004G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P01LogDown = N3.frac (-80167659831) (469588154057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt23 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-80167659831 : Int) * 469588154057 = (-80167659831 : Int) * 469588154057 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P01LogDown = q11EdgeS004G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P01LogH0 : Rat := ((28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924 : Rat) / 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695)
def q11EdgeS004G036082P01LogH1 : Rat := ((132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167 : Rat) / 390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165)
def q11EdgeS004G036082P01LogH2 : Rat := ((120461772079919709621863957165765381331438364291296790528728567149192864 : Rat) / 589746654707137063721329278645232025089806718425509313457675272621338695)
def q11EdgeS004G036082P01LogH3 : Rat := ((547300089204505815448523600084039931529807777175 : Rat) / 3744201873243969080168925892115803082567167188077)
def q11EdgeS004G036082P01LogH4 : Rat := ((2483485061882278799688788 : Rat) / 21830790408635415790365651)
def q11EdgeS004G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P01LogP1 : Rat := ((6426853682778930948561 : Rat) / 220513034430660765559249)
def q11EdgeS004G036082P01LogP2 : Rat := ((41304448259849107594172764325830139227970721 : Rat) / 48625998353817780261934102495010429643729444001)
def q11EdgeS004G036082P01LogP3 : Rat := ((265457645413963042968856403340638017956286637669650651931665082481 : Rat) / 10722666449220673885842350520822400456178303971372896608321368593115249)
def q11EdgeS004G036082P01LogP4 : Rat := ((1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841 : Rat) / 2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001)
def q11EdgeS004G036082P01LogP5 : Rat := ((10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801 : Rat) / 521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249)
def q11EdgeS004G036082P01LogP6 : Rat := ((70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361 : Rat) / 114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001)
theorem q11EdgeS004G036082P01LogH6_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 6 0 = q11EdgeS004G036082P01LogH6 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P01LogH5_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 5 1 = q11EdgeS004G036082P01LogH5 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 220513034430660765559249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH6)) = q11EdgeS004G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 5 0 q11EdgeS004G036082P01LogH6 q11EdgeS004G036082P01LogH5 q11EdgeS004G036082P01LogH6_exact hBridge32
theorem q11EdgeS004G036082P01LogH4_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 4 2 = q11EdgeS004G036082P01LogH4 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH4 = N3.frac (2483485061882278799688788) (21830790408635415790365651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2425643378737268421151739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (1 : Int) * (2425643378737268421151739 : Int) = (6426853682778930948561 : Int) * 220513034430660765559249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH5) = N3.frac (6426853682778930948561) (2425643378737268421151739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2425643378737268421151739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21830790408635415790365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2425643378737268421151739 + (6426853682778930948561 : Int) * 9) * (21830790408635415790365651 : Int) = (2483485061882278799688788 : Int) * 9 * 2425643378737268421151739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH5)) = N3.frac (2483485061882278799688788) (21830790408635415790365651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21830790408635415790365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21830790408635415790365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2483485061882278799688788 : Int) * 21830790408635415790365651 = (2483485061882278799688788 : Int) * 21830790408635415790365651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH5)) = q11EdgeS004G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 4 1 q11EdgeS004G036082P01LogH5 q11EdgeS004G036082P01LogH4 q11EdgeS004G036082P01LogH5_exact hBridge32
theorem q11EdgeS004G036082P01LogH3_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 3 3 = q11EdgeS004G036082P01LogH3 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH3 = N3.frac (547300089204505815448523600084039931529807777175) (3744201873243969080168925892115803082567167188077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH4 = N3.frac (2483485061882278799688788) (21830790408635415790365651) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21830790408635415790365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (534885981891995582881275127445114726081023884011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (2483485061882278799688788 : Int) * (534885981891995582881275127445114726081023884011 : Int) = (1773443901787176081035496091275029349826270452 : Int) * 220513034430660765559249 * 21830790408635415790365651 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH4) = N3.frac (1773443901787176081035496091275029349826270452) (534885981891995582881275127445114726081023884011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (534885981891995582881275127445114726081023884011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3744201873243969080168925892115803082567167188077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 534885981891995582881275127445114726081023884011 + (1773443901787176081035496091275029349826270452 : Int) * 7) * (3744201873243969080168925892115803082567167188077 : Int) = (547300089204505815448523600084039931529807777175 : Int) * 7 * 534885981891995582881275127445114726081023884011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH4)) = N3.frac (547300089204505815448523600084039931529807777175) (3744201873243969080168925892115803082567167188077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3744201873243969080168925892115803082567167188077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3744201873243969080168925892115803082567167188077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (547300089204505815448523600084039931529807777175 : Int) * 3744201873243969080168925892115803082567167188077 = (547300089204505815448523600084039931529807777175 : Int) * 3744201873243969080168925892115803082567167188077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH4)) = q11EdgeS004G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 3 2 q11EdgeS004G036082P01LogH4 q11EdgeS004G036082P01LogH3 q11EdgeS004G036082P01LogH4_exact hBridge32
theorem q11EdgeS004G036082P01LogH2_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 2 4 = q11EdgeS004G036082P01LogH2 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH2 = N3.frac (120461772079919709621863957165765381331438364291296790528728567149192864) (589746654707137063721329278645232025089806718425509313457675272621338695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH3 = N3.frac (547300089204505815448523600084039931529807777175) (3744201873243969080168925892115803082567167188077) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3744201873243969080168925892115803082567167188077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117949330941427412744265855729046405017961343685101862691535054524267739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (547300089204505815448523600084039931529807777175 : Int) * (117949330941427412744265855729046405017961343685101862691535054524267739 : Int) = (502488227698459375519620287343795262695404121238985567438702524985025 : Int) * 220513034430660765559249 * 3744201873243969080168925892115803082567167188077 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH3) = N3.frac (502488227698459375519620287343795262695404121238985567438702524985025) (117949330941427412744265855729046405017961343685101862691535054524267739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117949330941427412744265855729046405017961343685101862691535054524267739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589746654707137063721329278645232025089806718425509313457675272621338695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117949330941427412744265855729046405017961343685101862691535054524267739 + (502488227698459375519620287343795262695404121238985567438702524985025 : Int) * 5) * (589746654707137063721329278645232025089806718425509313457675272621338695 : Int) = (120461772079919709621863957165765381331438364291296790528728567149192864 : Int) * 5 * 117949330941427412744265855729046405017961343685101862691535054524267739 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH3)) = N3.frac (120461772079919709621863957165765381331438364291296790528728567149192864) (589746654707137063721329278645232025089806718425509313457675272621338695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589746654707137063721329278645232025089806718425509313457675272621338695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589746654707137063721329278645232025089806718425509313457675272621338695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120461772079919709621863957165765381331438364291296790528728567149192864 : Int) * 589746654707137063721329278645232025089806718425509313457675272621338695 = (120461772079919709621863957165765381331438364291296790528728567149192864 : Int) * 589746654707137063721329278645232025089806718425509313457675272621338695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH3)) = q11EdgeS004G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 2 3 q11EdgeS004G036082P01LogH3 q11EdgeS004G036082P01LogH2 q11EdgeS004G036082P01LogH3_exact hBridge32
theorem q11EdgeS004G036082P01LogH1_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 1 5 = q11EdgeS004G036082P01LogH1 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH1 = N3.frac (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167) (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH2 = N3.frac (120461772079919709621863957165765381331438364291296790528728567149192864) (589746654707137063721329278645232025089806718425509313457675272621338695) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589746654707137063721329278645232025089806718425509313457675272621338695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (120461772079919709621863957165765381331438364291296790528728567149192864 : Int) * (130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055 : Int) = (774190183525908186439198046130367696138115415497651264992267998124691864857344429161052268704 : Int) * 220513034430660765559249 * 589746654707137063721329278645232025089806718425509313457675272621338695 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH2) = N3.frac (774190183525908186439198046130367696138115415497651264992267998124691864857344429161052268704) (130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055 + (774190183525908186439198046130367696138115415497651264992267998124691864857344429161052268704 : Int) * 3) * (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 : Int) = (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167 : Int) * 3 * 130046824374801921177223375467484633193860867234335481564527758873563414846631346251012718840055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH2)) = N3.frac (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167) (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167 : Int) * 390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 = (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167 : Int) * 390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH2)) = q11EdgeS004G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 1 4 q11EdgeS004G036082P01LogH2 q11EdgeS004G036082P01LogH1 q11EdgeS004G036082P01LogH2_exact hBridge32
theorem q11EdgeS004G036082P01LogH0_exact : hsum (q11EdgeS004G036082P01LogY ^ 2) 0 6 = q11EdgeS004G036082P01LogH0 := by
  have hBridge1 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt2 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge6 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge8 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P01LogH0 = N3.frac (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924) (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P01LogH1 = N3.frac (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167) (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165) := rfl
  have hInt19 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6426853682778930948561 : Int) * (132369394925379645736540969605875736282275213480828435359504562867937490441203379538495875646167 : Int) * (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) = (283572911087798303266471839907326187171448301559348393962803787102094967463205984100282032653540667989716386704605229 : Int) * 220513034430660765559249 * 390140473124405763531670126402453899581582601703006444693583276620690244539894038753038156520165 := rfl
  have hBridge23 : ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH1) = N3.frac (283572911087798303266471839907326187171448301559348393962803787102094967463205984100282032653540667989716386704605229) (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 + (283572911087798303266471839907326187171448301559348393962803787102094967463205984100282032653540667989716386704605229 : Int) * 1) * (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) = (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924 : Int) * 1 * 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH1)) = N3.frac (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924) (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924 : Int) * 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 = (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924 : Int) * 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P01LogY ^ 2) * q11EdgeS004G036082P01LogH1)) = q11EdgeS004G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 0 5 q11EdgeS004G036082P01LogH1 q11EdgeS004G036082P01LogH0 q11EdgeS004G036082P01LogH1_exact hBridge32
theorem q11EdgeS004G036082P01LogP0_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P01LogP0 := by
  have hBridge1 : q11EdgeS004G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P01LogP1_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P01LogP1 := by
  have hBridge1 : q11EdgeS004G036082P01LogP1 = N3.frac (6426853682778930948561) (220513034430660765559249) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6426853682778930948561 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 1 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP0 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6426853682778930948561 : Int) * 220513034430660765559249 = (6426853682778930948561 : Int) * 220513034430660765559249 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP0 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 0 q11EdgeS004G036082P01LogP0 q11EdgeS004G036082P01LogP1 q11EdgeS004G036082P01LogP0_exact hBridge19
theorem q11EdgeS004G036082P01LogP2_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P01LogP2 := by
  have hBridge1 : q11EdgeS004G036082P01LogP2 = N3.frac (41304448259849107594172764325830139227970721) (48625998353817780261934102495010429643729444001) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP1 = N3.frac (6426853682778930948561) (220513034430660765559249) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48625998353817780261934102495010429643729444001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6426853682778930948561 : Int) * (6426853682778930948561 : Int) * (48625998353817780261934102495010429643729444001 : Int) = (41304448259849107594172764325830139227970721 : Int) * 220513034430660765559249 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP1 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (41304448259849107594172764325830139227970721) (48625998353817780261934102495010429643729444001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48625998353817780261934102495010429643729444001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48625998353817780261934102495010429643729444001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41304448259849107594172764325830139227970721 : Int) * 48625998353817780261934102495010429643729444001 = (41304448259849107594172764325830139227970721 : Int) * 48625998353817780261934102495010429643729444001 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP1 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 1 q11EdgeS004G036082P01LogP1 q11EdgeS004G036082P01LogP2 q11EdgeS004G036082P01LogP1_exact hBridge19
theorem q11EdgeS004G036082P01LogP3_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P01LogP3 := by
  have hBridge1 : q11EdgeS004G036082P01LogP3 = N3.frac (265457645413963042968856403340638017956286637669650651931665082481) (10722666449220673885842350520822400456178303971372896608321368593115249) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP2 = N3.frac (41304448259849107594172764325830139227970721) (48625998353817780261934102495010429643729444001) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (48625998353817780261934102495010429643729444001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10722666449220673885842350520822400456178303971372896608321368593115249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41304448259849107594172764325830139227970721 : Int) * (6426853682778930948561 : Int) * (10722666449220673885842350520822400456178303971372896608321368593115249 : Int) = (265457645413963042968856403340638017956286637669650651931665082481 : Int) * 48625998353817780261934102495010429643729444001 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP2 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (265457645413963042968856403340638017956286637669650651931665082481) (10722666449220673885842350520822400456178303971372896608321368593115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10722666449220673885842350520822400456178303971372896608321368593115249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10722666449220673885842350520822400456178303971372896608321368593115249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265457645413963042968856403340638017956286637669650651931665082481 : Int) * 10722666449220673885842350520822400456178303971372896608321368593115249 = (265457645413963042968856403340638017956286637669650651931665082481 : Int) * 10722666449220673885842350520822400456178303971372896608321368593115249 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP2 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 2 q11EdgeS004G036082P01LogP2 q11EdgeS004G036082P01LogP3 q11EdgeS004G036082P01LogP2_exact hBridge19
theorem q11EdgeS004G036082P01LogP4_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P01LogP4 := by
  have hBridge1 : q11EdgeS004G036082P01LogP4 = N3.frac (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841) (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP3 = N3.frac (265457645413963042968856403340638017956286637669650651931665082481) (10722666449220673885842350520822400456178303971372896608321368593115249) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (10722666449220673885842350520822400456178303971372896608321368593115249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (265457645413963042968856403340638017956286637669650651931665082481 : Int) * (6426853682778930948561 : Int) * (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 : Int) = (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841 : Int) * 10722666449220673885842350520822400456178303971372896608321368593115249 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP3 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841) (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841 : Int) * 2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 = (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841 : Int) * 2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP3 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 3 q11EdgeS004G036082P01LogP3 q11EdgeS004G036082P01LogP4 q11EdgeS004G036082P01LogP3_exact hBridge19
theorem q11EdgeS004G036082P01LogP5_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P01LogP5 := by
  have hBridge1 : q11EdgeS004G036082P01LogP5 = N3.frac (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801) (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP4 = N3.frac (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841) (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1706057446050551972461386811712985865767064872880223493333952444604472474691087633259841 : Int) * (6426853682778930948561 : Int) * (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 : Int) = (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801 : Int) * 2364487715905489475949515917590629694433833949715190573900504706792062088120569931836594888001 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP4 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801) (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801 : Int) * 521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 = (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801 : Int) * 521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP4 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 4 q11EdgeS004G036082P01LogP4 q11EdgeS004G036082P01LogP5 q11EdgeS004G036082P01LogP4_exact hBridge19
theorem q11EdgeS004G036082P01LogP6_exact : (q11EdgeS004G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P01LogP6 := by
  have hBridge1 : q11EdgeS004G036082P01LogP6 = N3.frac (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361) (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001) := rfl
  have hBridge2 : q11EdgeS004G036082P01LogP5 = N3.frac (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801) (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249) := rfl
  have hBridge3 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hInt4 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge8 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge10 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge9.trans hBridge8
  have hInt11 : (521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10964581580182407247097539964750821517812150218306651962421630094019447595659094919574818749212426442718038801 : Int) * (6426853682778930948561 : Int) * (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 : Int) = (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361 : Int) * 521400361108341631483995941863500434274646004937133345988744214247049022344295745044716720782077128305283835284671249 * 220513034430660765559249 := rfl
  have hBridge15 : (q11EdgeS004G036082P01LogP5 * (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361) (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361 : Int) * 114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 = (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361 : Int) * 114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 := rfl
  have hBridge19 : (q11EdgeS004G036082P01LogP5 * (q11EdgeS004G036082P01LogY ^ 2)) = q11EdgeS004G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01LogY ^ 2) 5 q11EdgeS004G036082P01LogP5 q11EdgeS004G036082P01LogP6 q11EdgeS004G036082P01LogP5_exact hBridge19
def q11EdgeS004G036082P01LogPositive : QI := ⟨((572559617895 : Rat) / 549755813888), ((572559618133 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P01LogPositive_exact : logPos q11EdgeS004G036082P01LogArgument q11EdgeS004G036082P01LogK = q11EdgeS004G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P01LogArgument q11EdgeS004G036082P01LogK q11EdgeS004G036082P01LogDown q11EdgeS004G036082P01LogUp q11EdgeS004G036082P01LogY q11EdgeS004G036082P01LogH0 q11EdgeS004G036082P01LogP6 q11EdgeS004G036082P01LogPositive
    q11EdgeS004G036082P01LogDown_exact q11EdgeS004G036082P01LogUp_exact q11EdgeS004G036082P01LogY_exact q11EdgeS004G036082P01LogH0_exact q11EdgeS004G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01LogDown = N3.frac (194710247113) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082P01LogUp = N3.frac (778840988453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P01LogY = N3.frac (-80167659831) (469588154057) := rfl
  have hBridge7 : q11EdgeS004G036082P01LogH0 = N3.frac (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924) (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695) := rfl
  have hBridge8 : q11EdgeS004G036082P01LogP6 = N3.frac (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361) (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (194710247113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194710247112 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (469588154057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469588154056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-80167659831 : Int) * 1 < (0 : Int) * 469588154057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80167659830 rfl
  have hBridge16 : q11EdgeS004G036082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P01LogY) = N3.frac (80167659831) (469588154057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-80167659831) (469588154057))
  have hInt18 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-80167659831 : Int) * (28960592772046588034886248642399850072276978573101682423343735570689791196399471961559701675667782724780327327361523924 : Int) * (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) = (-2321702949853548195264955541943596744079701581860891443088412326815873834657371380202340472132775495246207575380752028697000296844 : Int) * 469588154057 * 28677019860958789731619776802492523885105530271542334029380931783587696228936265977459419643014242056790610940656918695 := rfl
  have hBridge22 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0) = N3.frac (-2321702949853548195264955541943596744079701581860891443088412326815873834657371380202340472132775495246207575380752028697000296844) (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2321702949853548195264955541943596744079701581860891443088412326815873834657371380202340472132775495246207575380752028697000296844 : Int) * (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) = (-4643405899707096390529911083887193488159403163721782886176824653631747669314742760404680944265550990492415150761504057394000593688 : Int) * 1 * 13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) = N3.frac (-4643405899707096390529911083887193488159403163721782886176824653631747669314742760404680944265550990492415150761504057394000593688) (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53991168392754472576824904158287232375073409468500614739968047521542990167819302339733138525211794064386753667230458889611339705529960131208388707078057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80167659831 : Int) * (70467761508725334178458259291987055003108810123734637896738602646456065415526133329524887344549667058670272656740516176328533115361 : Int) * (53991168392754472576824904158287232375073409468500614739968047521542990167819302339733138525211794064386753667230458889611339705529960131208388707078057 : Int) = (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 469588154057 * 114975575781242694544833153029732821267843648918438276344630843839171956771691691361845367414414393685418932495391652782991658466962596332001 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) = N3.frac (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991) (53991168392754472576824904158287232375073409468500614739968047521542990167819302339733138525211794064386753667230458889611339705529960131208388707078057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (469588154057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-80167659831 : Int) * (-80167659831 : Int) * (220513034430660765559249 : Int) = (6426853682778930948561 : Int) * 469588154057 * 469588154057 := rfl
  have hBridge37 : (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) = N3.frac (6426853682778930948561) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P01LogY ^ 2) = (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogY) := pow_two q11EdgeS004G036082P01LogY
  have hBridge39 : (q11EdgeS004G036082P01LogY ^ 2) = N3.frac (6426853682778930948561) (220513034430660765559249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 220513034430660765559249 - (6426853682778930948561 : Int) * 1) * (220513034430660765559249 : Int) = (214086180747881834610688 : Int) * 1 * 220513034430660765559249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2)) = N3.frac (214086180747881834610688) (220513034430660765559249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (53991168392754472576824904158287232375073409468500614739968047521542990167819302339733138525211794064386753667230458889611339705529960131208388707078057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (220513034430660765559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (52417595473047443476911978936534450322925410556701190293367259473303260640079445699027768513201460138523162683408478441258960593979678826089997647478784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (214086180747881834610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 220513034430660765559249 * (52417595473047443476911978936534450322925410556701190293367259473303260640079445699027768513201460138523162683408478441258960593979678826089997647478784 : Int) = (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 53991168392754472576824904158287232375073409468500614739968047521542990167819302339733138525211794064386753667230458889611339705529960131208388707078057 * (214086180747881834610688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))) = N3.frac (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991) (52417595473047443476911978936534450322925410556701190293367259473303260640079445699027768513201460138523162683408478441258960593979678826089997647478784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (52417595473047443476911978936534450322925410556701190293367259473303260640079445699027768513201460138523162683408478441258960593979678826089997647478784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * (26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 : Int) = (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 1 * 52417595473047443476911978936534450322925410556701190293367259473303260640079445699027768513201460138523162683408478441258960593979678826089997647478784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2)))) = N3.frac (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991) (26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G036082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((778840988453 : Int) * 274877906944 - (194710247113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (778840988452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (194710247113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (778840988452 : Int) = (1 : Int) * 1099511627776 * (194710247113 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) / q11EdgeS004G036082P01LogDown) = N3.frac (1) (778840988452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4643405899707096390529911083887193488159403163721782886176824653631747669314742760404680944265550990492415150761504057394000593688 : Int) * 26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 - (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615) * (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) = (-497044517675945108480280242652517286150049876842721865670185033130228089418592839989068778268246498260716669476547812576924946478711149274180212257088177 : Int) * 13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 * 26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) = N3.frac (-497044517675945108480280242652517286150049876842721865670185033130228089418592839989068778268246498260716669476547812576924946478711149274180212257088177) (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-497044517675945108480280242652517286150049876842721865670185033130228089418592839989068778268246498260716669476547812576924946478711149274180212257088177 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) * (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Int) = (143172879275050853803177737853985113086815596769155129898063963176076996175325121125650332129762851973509721556649893480666813825177407786317466661568721746821273691679 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogK : Rat) * L2.lo)) = N3.frac (143172879275050853803177737853985113086815596769155129898063963176076996175325121125650332129762851973509721556649893480666813825177407786317466661568721746821273691679) (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4643405899707096390529911083887193488159403163721782886176824653631747669314742760404680944265550990492415150761504057394000593688 : Int) * 26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 + (5649235533683527928830439578952413129544713737478727470217701601287366209918582722652102597486454600643784737537594330059258657291479328763991 : Int) * 13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615) * (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) = (-497044517054529199775092170481168932465284432592803354547525011406280913276982556898024678776515212537206663405731491447789570172192696972117486093049167 : Int) * 13466388820363564872220137433276814167749687916855698595186286558729586880923441209057541640789583842809277953392350820930583395615 * 26208797736523721738455989468267225161462705278350595146683629736651630320039722849513884256600730069261581341704239220629480296989839413044998823739392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) = N3.frac (-497044517054529199775092170481168932465284432592803354547525011406280913276982556898024678776515212537206663405731491447789570172192696972117486093049167) (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778840988452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-497044517054529199775092170481168932465284432592803354547525011406280913276982556898024678776515212537206663405731491447789570172192696972117486093049167 : Int) * 778840988452 + (1 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) * (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) = (-497044517052678393388574361522571815371250855025905614786977760442519049475464862211267660335789425646667481254617384133383363483154117517065740339223887 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 * 778840988452 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) / q11EdgeS004G036082P01LogDown)) = N3.frac (-497044517052678393388574361522571815371250855025905614786977760442519049475464862211267660335789425646667481254617384133383363483154117517065740339223887) (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-497044517052678393388574361522571815371250855025905614786977760442519049475464862211267660335789425646667481254617384133383363483154117517065740339223887 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560) * (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Int) = (143172879334490199648837837730480768162845296157499479344452986982489464647735626139004900350632053836559773769379968244075508754600215295871730229544068534792288655841 : Int) * 1441483875508804695615079420754697383880448790309282733067599635515839667602184756723263634113040153809386973793733157134621416334441167717474935305666560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) / q11EdgeS004G036082P01LogDown)) + ((q11EdgeS004G036082P01LogK : Rat) * L2.hi)) = N3.frac (143172879334490199648837837730480768162845296157499479344452986982489464647735626139004900350632053836559773769379968244075508754600215295871730229544068534792288655841) (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1145119235790 : Int) * 137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 ≤ (143172879275050853803177737853985113086815596769155129898063963176076996175325121125650332129762851973509721556649893480666813825177407786317466661568721746821273691679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58265524493359902508988430675446963676799237296300948650861070401786779397485492761668211547370698039985682971012330331832105494818886757679339295068790483582036475904 rfl
  have hInt115 : (143172879275050853803177737853985113086815596769155129898063963176076996175325121125650332129762851973509721556649893480666813825177407786317466661568721746821273691679 : Int) * 1099511627776 < ((1145119235790 : Int)+1) * 137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79205090465289226940386666671306860927277986510965547346338907045326226011963584532039028949554670632326764938698854850226363927945049067427752160931209516417963524095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogK : Rat) * L2.lo))) = N3.frac (1145119235790) 1099511627776 := root129_rdn_cert (1145119235790 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1145119236266 : Int)-1) * 137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 < (143172879334490199648837837730480768162845296157499479344452986982489464647735626139004900350632053836559773769379968244075508754600215295871730229544068534792288655841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113975323837383094476291466204232090538565150255675360709060499985463723624863701024265409535915315272208057883871613055527650651874377657318069175172590036196960239615 rfl
  have hInt119 : (143172879334490199648837837730480768162845296157499479344452986982489464647735626139004900350632053836559773769379968244075508754600215295871730229544068534792288655841 : Int) * 1099511627776 ≤ (1145119236266 : Int) * 137470614958649129449375097346753824604077223807266495997199977447113005409449077293707240496925368672312447909711185182058469422763935825107091456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23495291121266034973083631142521734065512073551591135288139477461649281784585376269441830961010053400104390025839572126530818770889558167789022280827409963803039760384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) / q11EdgeS004G036082P01LogDown)) + ((q11EdgeS004G036082P01LogK : Rat) * L2.hi))) = N3.frac (1145119236266) 1099511627776 := root129_rup_cert (1145119236266 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P01LogPositive.lo = N3.frac (572559617895) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082P01LogPositive.hi = N3.frac (572559618133) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1145119235790 : Int) * 549755813888 = (572559617895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogK : Rat) * L2.lo))) = q11EdgeS004G036082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1145119236266 : Int) * 549755813888 = (572559618133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P01LogY * q11EdgeS004G036082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P01LogY) * q11EdgeS004G036082P01LogP6) / ((1 : Rat) - (q11EdgeS004G036082P01LogY ^ 2))))) + ((q11EdgeS004G036082P01LogUp - q11EdgeS004G036082P01LogDown) / q11EdgeS004G036082P01LogDown)) + ((q11EdgeS004G036082P01LogK : Rat) * L2.hi))) = q11EdgeS004G036082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P01LogValue : QI := ⟨((572559617895 : Rat) / 549755813888), ((572559618133 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P01LogValue_exact : logI q11EdgeS004G036082P01LogArgument = q11EdgeS004G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P01LogArgument q11EdgeS004G036082P01LogK q11EdgeS004G036082P01LogPositive q11EdgeS004G036082P01LogValue q11EdgeS004G036082P01LogK_exact q11EdgeS004G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01LogArgument = N3.frac (1932871470287721420345877343749721) (682172191784934858340518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt7 : (0 : Int) * 682172191784934858340518025000000 < (1932871470287721420345877343749721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932871470287721420345877343749720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P01LogPositive.lo = N3.frac (572559617895) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082P01LogPositive.hi = N3.frac (572559618133) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082P01LogValue.lo = N3.frac (572559617895) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082P01LogValue.hi = N3.frac (572559618133) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (572559617895 : Int) * 549755813888 = (572559617895 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082P01LogPositive.lo = q11EdgeS004G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (572559618133 : Int) * 549755813888 = (572559618133 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082P01LogPositive.hi = q11EdgeS004G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P01AtanMagnitude : Rat := ((35045877659793061 : Rat) / 26545393750000000)
def q11EdgeS004G036082P01AtanReduced : Rat := ((26545393750000000 : Rat) / 35045877659793061)
def q11EdgeS004G036082P01AtanRatio : Rat := ((1043942020620817 : Rat) / 219819691889172244)
def q11EdgeS004G036082P01AtanDown : Rat := ((5221672273 : Rat) / 1099511627776)
def q11EdgeS004G036082P01AtanUp : Rat := ((2610836137 : Rat) / 549755813888)
def q11EdgeS004G036082P01AtanIndex : Nat := 3
theorem q11EdgeS004G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P01AtanArgument = q11EdgeS004G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P01AtanArgument = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (0 : Int) * 26545393750000000 ≤ (35045877659793061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35045877659793061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P01AtanMagnitude = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35045877659793061 : Int) * 26545393750000000 = (35045877659793061 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P01AtanArgument = q11EdgeS004G036082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P01AtanMagnitude = q11EdgeS004G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P01AtanMagnitude = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (1 : Int) * 26545393750000000 < (35045877659793061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8500483909793060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26545393750000000 * (35045877659793061 : Int) = (26545393750000000 : Int) * 1 * (35045877659793061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082P01AtanMagnitude) = N3.frac (26545393750000000) (35045877659793061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082P01AtanReduced = N3.frac (26545393750000000) (35045877659793061) := rfl
  have hInt14 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26545393750000000 : Int) * 35045877659793061 = (26545393750000000 : Int) * 35045877659793061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082P01AtanMagnitude) = q11EdgeS004G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082P01AtanIndex_exact : atIdx q11EdgeS004G036082P01AtanReduced = q11EdgeS004G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P01AtanReduced = N3.frac (26545393750000000) (35045877659793061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (35045877659793061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35045877659793060 rfl
  have hInt12 : (1 : Int) * 35045877659793061 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177317272340206939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (35045877659793061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35045877659793060 rfl
  have hInt24 : (3 : Int) * 35045877659793061 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107225517020620817 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (35045877659793061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35045877659793060 rfl
  have hInt36 : (5 : Int) * 35045877659793061 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37133761701034695 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P01AtanIndex]
theorem q11EdgeS004G036082P01AtanRatio_exact : (q11EdgeS004G036082P01AtanReduced - (q11EdgeS004G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P01AtanReduced * ((q11EdgeS004G036082P01AtanIndex : Rat) / 4)) = q11EdgeS004G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P01AtanReduced = N3.frac (26545393750000000) (35045877659793061) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140183510639172244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26545393750000000 : Int) * 4 - (3 : Int) * 35045877659793061) * (140183510639172244 : Int) = (1043942020620817 : Int) * 35045877659793061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P01AtanReduced - ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1043942020620817) (140183510639172244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26545393750000000 : Int) * (3 : Int) * (35045877659793061 : Int) = (19909045312500000 : Int) * 35045877659793061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P01AtanReduced * ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (19909045312500000) (35045877659793061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 35045877659793061 + (19909045312500000 : Int) * 1) * (35045877659793061 : Int) = (54954922972293061 : Int) * 1 * 35045877659793061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P01AtanReduced * ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54954922972293061) (35045877659793061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (140183510639172244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35045877659793061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219819691889172244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54954922972293061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1043942020620817 : Int) * 35045877659793061 * (219819691889172244 : Int) = (1043942020620817 : Int) * 140183510639172244 * (54954922972293061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P01AtanReduced - ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P01AtanReduced * ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1043942020620817) (219819691889172244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P01AtanRatio = N3.frac (1043942020620817) (219819691889172244) := rfl
  have hInt35 : (219819691889172244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (219819691889172244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1043942020620817 : Int) * 219819691889172244 = (1043942020620817 : Int) * 219819691889172244 := rfl
  have hBridge38 : ((q11EdgeS004G036082P01AtanReduced - ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P01AtanReduced * ((q11EdgeS004G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P01AtanDown_exact : rdn q11EdgeS004G036082P01AtanRatio = q11EdgeS004G036082P01AtanDown := by
  have hBridge1 : q11EdgeS004G036082P01AtanRatio = N3.frac (1043942020620817) (219819691889172244) := rfl
  have hInt2 : 0 < (219819691889172244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5221672273 : Int) * 219819691889172244 ≤ (1043942020620817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199467362325022380 rfl
  have hInt4 : (1043942020620817 : Int) * 1099511627776 < ((5221672273 : Int)+1) * 219819691889172244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20352329564149863 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P01AtanRatio) = N3.frac (5221672273) 1099511627776 := root129_rdn_cert (5221672273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5221672273 : Int) * 1099511627776 = (5221672273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P01AtanRatio) = q11EdgeS004G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P01AtanUp_exact : rup q11EdgeS004G036082P01AtanRatio = q11EdgeS004G036082P01AtanUp := by
  have hBridge1 : q11EdgeS004G036082P01AtanRatio = N3.frac (1043942020620817) (219819691889172244) := rfl
  have hInt2 : 0 < (219819691889172244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5221672274 : Int)-1) * 219819691889172244 < (1043942020620817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199467362325022379 rfl
  have hInt4 : (1043942020620817 : Int) * 1099511627776 ≤ (5221672274 : Int) * 219819691889172244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20352329564149864 rfl
  have hBridge5 : (rup q11EdgeS004G036082P01AtanRatio) = N3.frac (5221672274) 1099511627776 := root129_rup_cert (5221672274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P01AtanUp = N3.frac (2610836137) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5221672274 : Int) * 549755813888 = (2610836137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P01AtanRatio) = q11EdgeS004G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P01AtanH0 : Rat := ((8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G036082P01AtanH1 : Rat := ((2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G036082P01AtanH2 : Rat := ((1224405290932450878628591222629517439342981063099106147087751405382221445413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G036082P01AtanH3 : Rat := ((144686124037506415113669844832181876807382639289599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G036082P01AtanH4 : Rat := ((13297938623008981368889175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P01AtanP1 : Rat := ((27265861326616986529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082P01AtanP2 : Rat := ((743427193882307816555828827284967467841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082P01AtanP3 : Rat := ((20270182774831005054974730875991477625438763189027137713889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082P01AtanP4 : Rat := ((552683992603722496626584588869404445078932198230668086359652962741711369201281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082P01AtanP5 : Rat := ((15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082P01AtanP6 : Rat := ((410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082P01AtanH6_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 6 0 = q11EdgeS004G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P01AtanH5_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 5 1 = q11EdgeS004G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27265861326616986529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH6)) = q11EdgeS004G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 5 0 q11EdgeS004G036082P01AtanH6 q11EdgeS004G036082P01AtanH5 q11EdgeS004G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c4ac29fff9f14b6 : q11EdgeS004G036082P01AtanH4 = N3.frac (13297938623008981368889175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanH4_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 4 2 = q11EdgeS004G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH4 = N3.frac (13297938623008981368889175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c4ac29fff9f14b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27265861326616986529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-27265861326616986529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH5) = N3.frac (-27265861326616986529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-27265861326616986529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297938623008981368889175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH5)) = N3.frac (13297938623008981368889175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297938623008981368889175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297938623008981368889175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH5)) = q11EdgeS004G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 4 1 q11EdgeS004G036082P01AtanH5 q11EdgeS004G036082P01AtanH4 q11EdgeS004G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_886125e5dd464e3e : q11EdgeS004G036082P01AtanH3 = N3.frac (144686124037506415113669844832181876807382639289599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanH3_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 3 3 = q11EdgeS004G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH3 = N3.frac (144686124037506415113669844832181876807382639289599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_886125e5dd464e3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH4 = N3.frac (13297938623008981368889175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c4ac29fff9f14b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27265861326616986529 : Int) * (13297938623008981368889175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-362579750424826927850515247163162650668923575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH4) = N3.frac (-362579750424826927850515247163162650668923575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-362579750424826927850515247163162650668923575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686124037506415113669844832181876807382639289599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH4)) = N3.frac (144686124037506415113669844832181876807382639289599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686124037506415113669844832181876807382639289599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686124037506415113669844832181876807382639289599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH4)) = q11EdgeS004G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 3 2 q11EdgeS004G036082P01AtanH4 q11EdgeS004G036082P01AtanH3 q11EdgeS004G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0ca8a46b8693fd6 : q11EdgeS004G036082P01AtanH2 = N3.frac (1224405290932450878628591222629517439342981063099106147087751405382221445413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanH2_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 2 4 = q11EdgeS004G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH2 = N3.frac (1224405290932450878628591222629517439342981063099106147087751405382221445413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0ca8a46b8693fd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH3 = N3.frac (144686124037506415113669844832181876807382639289599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_886125e5dd464e3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-27265861326616986529 : Int) * (144686124037506415113669844832181876807382639289599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3944991793892354526789077065018425093055487139558178104338422712811871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH3) = N3.frac (-3944991793892354526789077065018425093055487139558178104338422712811871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3944991793892354526789077065018425093055487139558178104338422712811871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224405290932450878628591222629517439342981063099106147087751405382221445413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH3)) = N3.frac (1224405290932450878628591222629517439342981063099106147087751405382221445413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224405290932450878628591222629517439342981063099106147087751405382221445413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224405290932450878628591222629517439342981063099106147087751405382221445413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH3)) = q11EdgeS004G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 2 3 q11EdgeS004G036082P01AtanH3 q11EdgeS004G036082P01AtanH2 q11EdgeS004G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8af72163f4448515 : q11EdgeS004G036082P01AtanH1 = N3.frac (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanH1_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 1 5 = q11EdgeS004G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH1 = N3.frac (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af72163f4448515
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH2 = N3.frac (1224405290932450878628591222629517439342981063099106147087751405382221445413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0ca8a46b8693fd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27265861326616986529 : Int) * (1224405290932450878628591222629517439342981063099106147087751405382221445413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-33384464870140332460535673376025270354034390435749477927683036057007495154475785525552729841477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH2) = N3.frac (-33384464870140332460535673376025270354034390435749477927683036057007495154475785525552729841477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-33384464870140332460535673376025270354034390435749477927683036057007495154475785525552729841477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH2)) = N3.frac (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH2)) = q11EdgeS004G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 1 4 q11EdgeS004G036082P01AtanH2 q11EdgeS004G036082P01AtanH1 q11EdgeS004G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c960050d332b39a2 : q11EdgeS004G036082P01AtanH0 = N3.frac (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanH0_exact : hsum (-q11EdgeS004G036082P01AtanDown ^ 2) 0 6 = q11EdgeS004G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge8 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (-27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P01AtanH0 = N3.frac (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c960050d332b39a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P01AtanH1 = N3.frac (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af72163f4448515
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27265861326616986529 : Int) * (2467031642023781004833789534952456667095769688931498199810905373998606775781485359490995657681903803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-67265742639796612161736464316712245515144243918694714480420040143025257428712802335606045462439622329857252791524869787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH1) = N3.frac (-67265742639796612161736464316712245515144243918694714480420040143025257428712802335606045462439622329857252791524869787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-67265742639796612161736464316712245515144243918694714480420040143025257428712802335606045462439622329857252791524869787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH1)) = N3.frac (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P01AtanDown ^ 2)) * q11EdgeS004G036082P01AtanH1)) = q11EdgeS004G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P01AtanDown ^ 2) 0 5 q11EdgeS004G036082P01AtanH1 q11EdgeS004G036082P01AtanH0 q11EdgeS004G036082P01AtanH1_exact hBridge33
theorem q11EdgeS004G036082P01AtanP0_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_541b9e019fb4e15b : q11EdgeS004G036082P01AtanP1 = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP1_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP1 = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_541b9e019fb4e15b
  have hBridge2 : q11EdgeS004G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP0 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27265861326616986529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (27265861326616986529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP0 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 0 q11EdgeS004G036082P01AtanP0 q11EdgeS004G036082P01AtanP1 q11EdgeS004G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_449d077d22a3a112 : q11EdgeS004G036082P01AtanP2 = N3.frac (743427193882307816555828827284967467841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP2_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP2 = N3.frac (743427193882307816555828827284967467841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_449d077d22a3a112
  have hBridge2 : q11EdgeS004G036082P01AtanP1 = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_541b9e019fb4e15b
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27265861326616986529 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (743427193882307816555828827284967467841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP1 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (743427193882307816555828827284967467841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743427193882307816555828827284967467841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (743427193882307816555828827284967467841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP1 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 1 q11EdgeS004G036082P01AtanP1 q11EdgeS004G036082P01AtanP2 q11EdgeS004G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2286106c6f88776e : q11EdgeS004G036082P01AtanP3 = N3.frac (20270182774831005054974730875991477625438763189027137713889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP3_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP3 = N3.frac (20270182774831005054974730875991477625438763189027137713889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2286106c6f88776e
  have hBridge2 : q11EdgeS004G036082P01AtanP2 = N3.frac (743427193882307816555828827284967467841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_449d077d22a3a112
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743427193882307816555828827284967467841 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20270182774831005054974730875991477625438763189027137713889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP2 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (20270182774831005054974730875991477625438763189027137713889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20270182774831005054974730875991477625438763189027137713889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20270182774831005054974730875991477625438763189027137713889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP2 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 2 q11EdgeS004G036082P01AtanP2 q11EdgeS004G036082P01AtanP3 q11EdgeS004G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc0fe2a2361a131a : q11EdgeS004G036082P01AtanP4 = N3.frac (552683992603722496626584588869404445078932198230668086359652962741711369201281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP4_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP4 = N3.frac (552683992603722496626584588869404445078932198230668086359652962741711369201281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc0fe2a2361a131a
  have hBridge2 : q11EdgeS004G036082P01AtanP3 = N3.frac (20270182774831005054974730875991477625438763189027137713889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2286106c6f88776e
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20270182774831005054974730875991477625438763189027137713889 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (552683992603722496626584588869404445078932198230668086359652962741711369201281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP3 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (552683992603722496626584588869404445078932198230668086359652962741711369201281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552683992603722496626584588869404445078932198230668086359652962741711369201281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (552683992603722496626584588869404445078932198230668086359652962741711369201281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP3 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 3 q11EdgeS004G036082P01AtanP3 q11EdgeS004G036082P01AtanP4 q11EdgeS004G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4869c96c9afa838e : q11EdgeS004G036082P01AtanP5 = N3.frac (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP5_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP5 = N3.frac (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4869c96c9afa838e
  have hBridge2 : q11EdgeS004G036082P01AtanP4 = N3.frac (552683992603722496626584588869404445078932198230668086359652962741711369201281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc0fe2a2361a131a
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552683992603722496626584588869404445078932198230668086359652962741711369201281 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP4 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP4 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 4 q11EdgeS004G036082P01AtanP4 q11EdgeS004G036082P01AtanP5 q11EdgeS004G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_088e72daaca14a58 : q11EdgeS004G036082P01AtanP6 = N3.frac (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanP6_exact : (q11EdgeS004G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P01AtanP6 = N3.frac (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_088e72daaca14a58
  have hBridge2 : q11EdgeS004G036082P01AtanP5 = N3.frac (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4869c96c9afa838e
  have hBridge3 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5221672273 : Int) * (5221672273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27265861326616986529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P01AtanDown ^ 2) = (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanDown) := pow_two q11EdgeS004G036082P01AtanDown
  have hBridge10 : (q11EdgeS004G036082P01AtanDown ^ 2) = N3.frac (27265861326616986529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15069405099774105842637390620794755358341574323980160111028769687554661475686289948761941866543649 : Int) * (27265861326616986529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P01AtanP5 * (q11EdgeS004G036082P01AtanDown ^ 2)) = N3.frac (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P01AtanP5 * (q11EdgeS004G036082P01AtanDown ^ 2)) = q11EdgeS004G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P01AtanDown ^ 2) 5 q11EdgeS004G036082P01AtanP5 q11EdgeS004G036082P01AtanP6 q11EdgeS004G036082P01AtanP5_exact hBridge19
def q11EdgeS004G036082P01AtanSeries : QI := ⟨((734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727 : Rat) / (45045 * 2 ^ 520)), ((734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G036082P01AtanShifted : QI := ⟨((9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P01AtanPositive : QI := ⟨((13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P01AtanValue : QI := ⟨((1014350241555 : Rat) / 1099511627776), ((1014350241557 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_50d93497c0749bd6 : q11EdgeS004G036082P01AtanSeries.lo = N3.frac (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_629691385691924e : q11EdgeS004G036082P01AtanSeries.hi = N3.frac (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanSeries_exact : atser q11EdgeS004G036082P01AtanRatio = q11EdgeS004G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P01AtanRatio q11EdgeS004G036082P01AtanDown q11EdgeS004G036082P01AtanUp q11EdgeS004G036082P01AtanH0 q11EdgeS004G036082P01AtanP6 q11EdgeS004G036082P01AtanSeries
    q11EdgeS004G036082P01AtanDown_exact q11EdgeS004G036082P01AtanUp_exact q11EdgeS004G036082P01AtanH0_exact q11EdgeS004G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01AtanDown = N3.frac (5221672273) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P01AtanUp = N3.frac (2610836137) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082P01AtanH0 = N3.frac (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c960050d332b39a2
  have hBridge7 : q11EdgeS004G036082P01AtanP6 = N3.frac (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_088e72daaca14a58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5221672273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5221672273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5221672273 : Int) * (8947428561828498466545598194526119432306915427909340777243754250373200985030926026589385543070215146303074633632778539678053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (46720539635948136623984168182555898213963520716070135094241980931599643485792274480555855246356789721595403269089912964586319696724469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) = N3.frac (46720539635948136623984168182555898213963520716070135094241980931599643485792274480555855246356789721595403269089912964586319696724469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5221672273 : Int) * (410880309725055583777601995017010315353378114188112561101135237949025643069601667504024454248026950919557121223504321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) = N3.frac (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat)) = N3.frac (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46720539635948136623984168182555898213963520716070135094241980931599643485792274480555855246356789721595403269089912964586319696724469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) - ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat))) = N3.frac (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46720539635948136623984168182555898213963520716070135094241980931599643485792274480555855246356789721595403269089912964586319696724469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2145482320812974995195332935809806927035720695741095266504816220821684587782533636360329608660879394573383273332472348861391633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (734261666738942805163271262662045835842472022511026921268715383002133797979461057381427268722708615970410116072598572648470845733866207942749656896569882075417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) + ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat))) = N3.frac (734261666738942805163271262662045835842472022511026921268715383002133797979461057381427268722708615970410116072598572648470845733866207942749656896569882075417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2610836137 : Int) * 1099511627776 - (5221672273 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G036082P01AtanUp - q11EdgeS004G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((734261666738942805163271262662045835842472022511026921268715383002133797979461057381427268722708615970410116072598572648470845733866207942749656896569882075417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) + ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P01AtanUp - q11EdgeS004G036082P01AtanDown)) = N3.frac (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P01AtanSeries.lo = N3.frac (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50d93497c0749bd6
  have hBridge52 : q11EdgeS004G036082P01AtanSeries.hi = N3.frac (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_629691385691924e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) - ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat))) = q11EdgeS004G036082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanH0) + ((q11EdgeS004G036082P01AtanDown * q11EdgeS004G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P01AtanUp - q11EdgeS004G036082P01AtanDown)) = q11EdgeS004G036082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11a8feaeea6dda11 : q11EdgeS004G036082P01AtanShifted.lo = N3.frac (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ec59aee10224425 : q11EdgeS004G036082P01AtanShifted.hi = N3.frac (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanShifted_exact : atanS q11EdgeS004G036082P01AtanReduced = q11EdgeS004G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P01AtanReduced q11EdgeS004G036082P01AtanRatio q11EdgeS004G036082P01AtanIndex q11EdgeS004G036082P01AtanSeries q11EdgeS004G036082P01AtanShifted
    q11EdgeS004G036082P01AtanIndex_exact q11EdgeS004G036082P01AtanRatio_exact q11EdgeS004G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P01AtanSeries.lo = N3.frac (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50d93497c0749bd6
  have hBridge9 : q11EdgeS004G036082P01AtanSeries.hi = N3.frac (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_629691385691924e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (734261666738942805163271262647177643359238105794323264023553420997776253557975267184548892312414341777077157972621488460450951529472661858555623518960438058727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P01AtanSeries.lo) = N3.frac (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (734261666879561968612255132724629883058505198753472524605059008492584523225785927356563611081027804382905111913492976760834607062191662007223197708191723053337 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P01AtanSeries.hi) = N3.frac (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P01AtanShifted.lo = N3.frac (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a8feaeea6dda11
  have hBridge21 : q11EdgeS004G036082P01AtanShifted.hi = N3.frac (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec59aee10224425
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P01AtanSeries.lo) = q11EdgeS004G036082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P01AtanSeries.hi) = q11EdgeS004G036082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a53dd6270d51126e : q11EdgeS004G036082P01AtanPositive.lo = N3.frac (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_063f4a972f6dfa29 : q11EdgeS004G036082P01AtanPositive.hi = N3.frac (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P01AtanPositive_exact : atanP q11EdgeS004G036082P01AtanMagnitude = q11EdgeS004G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P01AtanMagnitude q11EdgeS004G036082P01AtanReduced q11EdgeS004G036082P01AtanShifted q11EdgeS004G036082P01AtanPositive
    q11EdgeS004G036082P01AtanReduced_exact q11EdgeS004G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01AtanMagnitude = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (1 : Int) * 26545393750000000 < (35045877659793061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8500483909793060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082P01AtanShifted.lo = N3.frac (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a8feaeea6dda11
  have hBridge24 : q11EdgeS004G036082P01AtanShifted.hi = N3.frac (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec59aee10224425
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9558440772134201364398223367662203133757753556536375674882532065516947886413326671380769601706427598653969282936002993579758223983171242127209189011033995653028622502331513801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P01AtanShifted.hi) = N3.frac (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9558440772120790875925895536834705279810595987251320520147209452368994293564463311602220301024675663549622215727935185570147112179541020972633015785253994670278807653223138359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P01AtanShifted.lo) = N3.frac (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082P01AtanPositive.lo = N3.frac (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53dd6270d51126e
  have hBridge46 : q11EdgeS004G036082P01AtanPositive.hi = N3.frac (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_063f4a972f6dfa29
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P01AtanShifted.hi) = q11EdgeS004G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P01AtanShifted.lo) = q11EdgeS004G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082P01AtanValue_exact : atanI q11EdgeS004G036082P01AtanArgument = q11EdgeS004G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P01AtanArgument q11EdgeS004G036082P01AtanMagnitude q11EdgeS004G036082P01AtanPositive q11EdgeS004G036082P01AtanValue
    q11EdgeS004G036082P01AtanMagnitude_exact q11EdgeS004G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01AtanArgument = N3.frac (35045877659793061) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (0 : Int) * 26545393750000000 ≤ (35045877659793061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35045877659793061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P01AtanPositive.lo = N3.frac (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53dd6270d51126e
  have hBridge10 : q11EdgeS004G036082P01AtanPositive.hi = N3.frac (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_063f4a972f6dfa29
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1014350241555 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7256300312349072273491078831887614147045747616171633303208784921137743967221198446502821381866236213959972394770367473932835667409347546310737655516314808143018649228970819584 rfl
  have hInt13 : (13602932206326295565574745260203195323171679257395550883005250261155669267771374981227836345993459752832707543061850100830470991476560853279894582967580948490456297229814498359 : Int) * 1099511627776 < ((1014350241555 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7488687680919098779983334157472306234114116480229352041018701046451290718683658085968868749015799061926196673882226865928183464701593206697980697010029383856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P01AtanPositive.lo) = N3.frac (1014350241555) 1099511627776 := root129_rdn_cert (1014350241555 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1014350241557 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7256300409622786775145296722593902290342398385858971463353627245319429050153499923029536404411236299888016054676812293813187751283291665952233242596654663977612876039151681535 rfl
  have hInt17 : (13602932206339706054120798030997034032386208891627405639646372194785627787341375770844330820104735970599413060924328085219512948623454046133775851853915653238249703841554594761 : Int) * 1099511627776 ≤ (1014350241557 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7488687583645384278329116266766018090817465710542013880873858722269605635751356609442153726470798975998153013975782046047831380827649087056485109929689528022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G036082P01AtanPositive.hi) = N3.frac (1014350241557) 1099511627776 := root129_rup_cert (1014350241557 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P01AtanValue.lo = N3.frac (1014350241555) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082P01AtanValue.hi = N3.frac (1014350241557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014350241555 : Int) * 1099511627776 = (1014350241555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P01AtanPositive.lo) = q11EdgeS004G036082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1014350241557 : Int) * 1099511627776 = (1014350241557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P01AtanPositive.hi) = q11EdgeS004G036082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P01 : EV := ⟨⟨((323864493143 : Rat) / 1099511627776), ((323864493465 : Rat) / 1099511627776)⟩, ⟨((572559617895 : Rat) / 1099511627776), ((572559618133 : Rat) / 1099511627776)⟩, ⟨((1014350241555 : Rat) / 1099511627776), ((1014350241557 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082P01AtU_exact : edge q11EdgeS004G036082P01U q11EdgeS004G036082Y = q11EdgeS004G036082P01 := by
  refine q11Edge082_exact q11EdgeS004G036082P01U q11EdgeS004G036082Y q11EdgeS004G036082P01LogArgument q11EdgeS004G036082P01AtanArgument q11EdgeS004G036082P01LogValue q11EdgeS004G036082P01AtanValue q11EdgeS004G036082P01
    q11EdgeS004G036082P01LogArgument_exact q11EdgeS004G036082P01AtanArgument_exact q11EdgeS004G036082P01LogValue_exact q11EdgeS004G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P01U = N3.frac (35045877659793061) (26118426288445000) := rfl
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
  have hInt17 : 0 < (26118426288445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26118426288444999 rfl
  have hInt18 : (0 : Int) * 26118426288445000 ≤ (35045877659793061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35045877659793061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P01LogValue.lo = N3.frac (572559617895) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082P01LogValue.hi = N3.frac (572559618133) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (572559617895 : Int) * (1099511627776 : Int) = (572559617895 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) = N3.frac (572559617895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (572559618133 : Int) * (1099511627776 : Int) = (572559618133 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) = N3.frac (572559618133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P01AtanValue.lo = N3.frac (1014350241555) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082P01AtanValue.hi = N3.frac (1014350241557) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((572559617895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-526952009881 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-526952009881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35045877659793061 : Int) * (-526952009881 : Int) * (28717513403355632049848320000 : Int) = (-18467495670871590236487235741 : Int) * 26118426288445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (-18467495670871590236487235741) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (1014350241555 : Int) * (358968917541945400623104 : Int) = (336579082031063591015625 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.lo) = N3.frac (336579082031063591015625) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18467495670871590236487235741 : Int) * 358968917541945400623104 + (336579082031063591015625 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (8458830891613497044762764259 : Int) * 28717513403355632049848320000 * 358968917541945400623104 := rfl
  have hBridge57 : ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.lo)) = N3.frac (8458830891613497044762764259) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((572559618133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-526952009643 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-526952009643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35045877659793061 : Int) * (-526952009643 : Int) * (28717513403355632049848320000 : Int) = (-18467495662530671353456487223 : Int) * 26118426288445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (-18467495662530671353456487223) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (1014350241557 : Int) * (358968917541945400623104 : Int) = (336579082031727225859375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.hi) = N3.frac (336579082031727225859375) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18467495662530671353456487223 : Int) * 358968917541945400623104 + (336579082031727225859375 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (8458830900007506715293512777 : Int) * 28717513403355632049848320000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.hi)) = N3.frac (8458830900007506715293512777) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (323864493143 : Int) * 28717513403355632049848320000 ≤ (8458830891613497044762764259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14788873540340199336374697984 rfl
  have hInt80 : (8458830891613497044762764259 : Int) * 1099511627776 < ((323864493143 : Int)+1) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13928639863015432713473622015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.lo))) = N3.frac (323864493143) 1099511627776 := root129_rdn_cert (323864493143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((323864493465 : Int)-1) * 28717513403355632049848320000 < (8458830900007506715293512777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25778307475931072220943613951 rfl
  have hInt84 : (8458830900007506715293512777 : Int) * 1099511627776 ≤ (323864493465 : Int) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2939205927424559828904706048 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.hi))) = N3.frac (323864493465) 1099511627776 := root129_rup_cert (323864493465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P01.g.lo = N3.frac (323864493143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (323864493143 : Int) * 1099511627776 = (323864493143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.lo))) = q11EdgeS004G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P01.g.hi = N3.frac (323864493465) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (323864493465 : Int) * 1099511627776 = (323864493465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P01AtanValue.hi))) = q11EdgeS004G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P01.l.lo = N3.frac (572559617895) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (572559617895 : Int) * 1099511627776 = (572559617895 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.lo) = q11EdgeS004G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P01.l.hi = N3.frac (572559618133) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (572559618133 : Int) * 1099511627776 = (572559618133 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P01LogValue.hi) = q11EdgeS004G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P01.a.lo = N3.frac (1014350241555) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1014350241555 : Int) * 1099511627776 = (1014350241555 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082P01AtanValue.lo = q11EdgeS004G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P01.a.hi = N3.frac (1014350241557) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1014350241557 : Int) * 1099511627776 = (1014350241557 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082P01AtanValue.hi = q11EdgeS004G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P01_exact : edge (q11EdgeS004G036082X - pinnedEdge 1) q11EdgeS004G036082Y = q11EdgeS004G036082P01 := by
  rw [q11EdgeS004G036082P01U_exact]
  exact q11EdgeS004G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
