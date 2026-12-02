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
def q11EdgeS004G036082P03U : Rat := ((28516271087681811 : Rat) / 26118426288445000)
def q11EdgeS004G036082P03LogArgument : Rat := ((1517835646088696638681661980239721 : Rat) / 682172191784934858340518025000000)
def q11EdgeS004G036082P03AtanArgument : Rat := ((28516271087681811 : Rat) / 26545393750000000)
theorem q11EdgeS004G036082P03U_exact : q11EdgeS004G036082X - pinnedEdge 3 = q11EdgeS004G036082P03U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (20 : Int) * 3264803286055625) * (26118426288445000 : Int) = (28516271087681811 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 3) = N3.frac (28516271087681811) (26118426288445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P03U = N3.frac (28516271087681811) (26118426288445000) := rfl
  have hInt9 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28516271087681811 : Int) * 26118426288445000 = (28516271087681811 : Int) * 26118426288445000 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 3) = q11EdgeS004G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P03LogArgument_exact : q11EdgeS004G036082P03U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P03LogArgument := by
  have hBridge1 : q11EdgeS004G036082P03U = N3.frac (28516271087681811) (26118426288445000) := rfl
  have hInt2 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28516271087681811 : Int) * (28516271087681811 : Int) * (682172191784934858340518025000000 : Int) = (813177716746157576181661980239721 : Int) * 26118426288445000 * 26118426288445000 := rfl
  have hBridge6 : (q11EdgeS004G036082P03U * q11EdgeS004G036082P03U) = N3.frac (813177716746157576181661980239721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03U ^ 2) = (q11EdgeS004G036082P03U * q11EdgeS004G036082P03U) := pow_two q11EdgeS004G036082P03U
  have hBridge8 : (q11EdgeS004G036082P03U ^ 2) = N3.frac (813177716746157576181661980239721) (682172191784934858340518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((813177716746157576181661980239721 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 682172191784934858340518025000000) * (682172191784934858340518025000000 : Int) = (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P03U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P03LogArgument = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := rfl
  have hInt23 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 = (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P03U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P03AtanArgument_exact : q11EdgeS004G036082P03U / q11EdgeS004G036082Y = q11EdgeS004G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P03U = N3.frac (28516271087681811) (26118426288445000) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28516271087681811 : Int) * 5223685257689 * (26545393750000000 : Int) = (28516271087681811 : Int) * 26118426288445000 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P03U / q11EdgeS004G036082Y) = N3.frac (28516271087681811) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P03AtanArgument = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hInt10 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28516271087681811 : Int) * 26545393750000000 = (28516271087681811 : Int) * 26545393750000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P03U / q11EdgeS004G036082Y) = q11EdgeS004G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P03LogK : Int := 1
def q11EdgeS004G036082P03LogDown : Rat := ((1223208716233 : Rat) / 1099511627776)
def q11EdgeS004G036082P03LogUp : Rat := ((611604358117 : Rat) / 549755813888)
def q11EdgeS004G036082P03LogY : Rat := ((123697088457 : Rat) / 2322720344009)
theorem q11EdgeS004G036082P03LogK_exact : logRed q11EdgeS004G036082P03LogArgument = q11EdgeS004G036082P03LogK := by
  have hBridge1 : q11EdgeS004G036082P03LogArgument = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := rfl
  have hInt2 : (682172191784934858340518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (183931485879662826165106846750681 : Int) * 1517835646088696638681661980239721 + (-409248235369622100153579872334492 : Int) * 682172191784934858340518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P03LogArgument.num = (1517835646088696638681661980239721 : Int) ∧ q11EdgeS004G036082P03LogArgument.den = (682172191784934858340518025000000 : Nat) := N3.canonical hInt2 (183931485879662826165106846750681) (-409248235369622100153579872334492) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1517835646088696638681661980239721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1517835646088696638681661980239721 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1517835646088696638681661980239721 = 110 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1517835646088696638681661980239721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P03LogArgument / pow2z (1 : Int)) = N3.frac (1517835646088696638681661980239721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1364344383569869716681036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364344383569869716681036049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1517835646088696638681661980239721 : Int) * 3 ≤ (4 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903870596013388950679158259280837 rfl
  have hBridge42 : (q11EdgeS004G036082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1364344383569869716681036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364344383569869716681036049999999 rfl
  have hInt45 : (2 : Int) * 1364344383569869716681036050000000 ≤ (1517835646088696638681661980239721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1824818171126350482682913840719163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 109 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1517835646088696638681661980239721 : Int) - (Nat.log2 682172191784934858340518025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G036082P03LogDown_exact : rdn (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK) = q11EdgeS004G036082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogArgument = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1517835646088696638681661980239721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK) = N3.frac (1517835646088696638681661980239721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1223208716233 : Int) * 1364344383569869716681036050000000 ≤ (1517835646088696638681661980239721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1215415070660358317493983752090496 rfl
  have hInt18 : (1517835646088696638681661980239721 : Int) * 1099511627776 < ((1223208716233 : Int)+1) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148929312909511399187052297909503 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK)) = N3.frac (1223208716233) 1099511627776 := root129_rdn_cert (1223208716233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P03LogDown = N3.frac (1223208716233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223208716233 : Int) * 1099511627776 = (1223208716233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK)) = q11EdgeS004G036082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P03LogUp_exact : rup (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK) = q11EdgeS004G036082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogArgument = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1517835646088696638681661980239721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1517835646088696638681661980239721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK) = N3.frac (1517835646088696638681661980239721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1223208716234 : Int)-1) * 1364344383569869716681036050000000 < (1517835646088696638681661980239721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215415070660358317493983752090495 rfl
  have hInt18 : (1517835646088696638681661980239721 : Int) * 1099511627776 ≤ (1223208716234 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148929312909511399187052297909504 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK)) = N3.frac (1223208716234) 1099511627776 := root129_rup_cert (1223208716234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P03LogUp = N3.frac (611604358117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223208716234 : Int) * 549755813888 = (611604358117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P03LogArgument / pow2z q11EdgeS004G036082P03LogK)) = q11EdgeS004G036082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P03LogY_exact : logCoordinate q11EdgeS004G036082P03LogDown = q11EdgeS004G036082P03LogY := by
  have hBridge1 : q11EdgeS004G036082P03LogDown = N3.frac (1223208716233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1223208716233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (123697088457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P03LogDown - (1 : Rat)) = N3.frac (123697088457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1223208716233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2322720344009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P03LogDown + (1 : Rat)) = N3.frac (2322720344009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123697088457 : Int) * 1099511627776 * (2322720344009 : Int) = (123697088457 : Int) * 1099511627776 * (2322720344009 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P03LogDown - (1 : Rat)) / (q11EdgeS004G036082P03LogDown + (1 : Rat))) = N3.frac (123697088457) (2322720344009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P03LogDown = ((q11EdgeS004G036082P03LogDown - (1 : Rat)) / (q11EdgeS004G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P03LogDown = N3.frac (123697088457) (2322720344009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt23 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123697088457 : Int) * 2322720344009 = (123697088457 : Int) * 2322720344009 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P03LogDown = q11EdgeS004G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P03LogH0 : Rat := ((1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572 : Rat) / 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385)
def q11EdgeS004G036082P03LogH1 : Rat := ((326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089 : Rat) / 978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755)
def q11EdgeS004G036082P03LogH2 : Rat := ((12115828412986489099138105275812390593566374208292329951693653010931432296032 : Rat) / 60456398564122633474746458636256060554925296463227794178559919200014101964785)
def q11EdgeS004G036082P03LogH3 : Rat := ((320877704549824153199516739440194195702275273034135 : Rat) / 2241188680872264185448036965999855185442182071513197)
def q11EdgeS004G036082P03LogH4 : Rat := ((59483036488440810267880532 : Rat) / 534107949850855442917016019)
def q11EdgeS004G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P03LogP1 : Rat := ((15300969692738882640849 : Rat) / 5395029796473287302192081)
def q11EdgeS004G036082P03LogP2 : Rat := ((234119673538113816651696887853963992323440801 : Rat) / 29106346504834599811013467090907210200547819110561)
def q11EdgeS004G036082P03LogP3 : Rat := ((3582258029280600878092606281726166355914899864158102394409195880049 : Rat) / 157029606660058788246094697756509248194611159644747517346908881038997667441)
def q11EdgeS004G036082P03LogP4 : Rat := ((54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601 : Rat) / 847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721)
def q11EdgeS004G036082P03LogP5 : Rat := ((838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249 : Rat) / 4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401)
def q11EdgeS004G036082P03LogP6 : Rat := ((12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401 : Rat) / 24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481)
theorem q11EdgeS004G036082P03LogH6_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 6 0 = q11EdgeS004G036082P03LogH6 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P03LogH5_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 5 1 = q11EdgeS004G036082P03LogH5 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5395029796473287302192081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH6)) = q11EdgeS004G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 5 0 q11EdgeS004G036082P03LogH6 q11EdgeS004G036082P03LogH5 q11EdgeS004G036082P03LogH6_exact hBridge32
theorem q11EdgeS004G036082P03LogH4_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 4 2 = q11EdgeS004G036082P03LogH4 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH4 = N3.frac (59483036488440810267880532) (534107949850855442917016019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59345327761206160324112891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (1 : Int) * (59345327761206160324112891 : Int) = (15300969692738882640849 : Int) * 5395029796473287302192081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH5) = N3.frac (15300969692738882640849) (59345327761206160324112891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59345327761206160324112891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (534107949850855442917016019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59345327761206160324112891 + (15300969692738882640849 : Int) * 9) * (534107949850855442917016019 : Int) = (59483036488440810267880532 : Int) * 9 * 59345327761206160324112891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH5)) = N3.frac (59483036488440810267880532) (534107949850855442917016019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (534107949850855442917016019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (534107949850855442917016019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59483036488440810267880532 : Int) * 534107949850855442917016019 = (59483036488440810267880532 : Int) * 534107949850855442917016019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH5)) = q11EdgeS004G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 4 1 q11EdgeS004G036082P03LogH5 q11EdgeS004G036082P03LogH4 q11EdgeS004G036082P03LogH5_exact hBridge32
theorem q11EdgeS004G036082P03LogH3_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 3 3 = q11EdgeS004G036082P03LogH3 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH3 = N3.frac (320877704549824153199516739440194195702275273034135) (2241188680872264185448036965999855185442182071513197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH4 = N3.frac (59483036488440810267880532) (534107949850855442917016019) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (534107949850855442917016019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320169811553180597921148137999979312206026010216171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (59483036488440810267880532 : Int) * (320169811553180597921148137999979312206026010216171 : Int) = (101127570949079325481228777173554785178466116852 : Int) * 5395029796473287302192081 * 534107949850855442917016019 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH4) = N3.frac (101127570949079325481228777173554785178466116852) (320169811553180597921148137999979312206026010216171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320169811553180597921148137999979312206026010216171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2241188680872264185448036965999855185442182071513197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 320169811553180597921148137999979312206026010216171 + (101127570949079325481228777173554785178466116852 : Int) * 7) * (2241188680872264185448036965999855185442182071513197 : Int) = (320877704549824153199516739440194195702275273034135 : Int) * 7 * 320169811553180597921148137999979312206026010216171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH4)) = N3.frac (320877704549824153199516739440194195702275273034135) (2241188680872264185448036965999855185442182071513197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2241188680872264185448036965999855185442182071513197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2241188680872264185448036965999855185442182071513197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320877704549824153199516739440194195702275273034135 : Int) * 2241188680872264185448036965999855185442182071513197 = (320877704549824153199516739440194195702275273034135 : Int) * 2241188680872264185448036965999855185442182071513197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH4)) = q11EdgeS004G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 3 2 q11EdgeS004G036082P03LogH4 q11EdgeS004G036082P03LogH3 q11EdgeS004G036082P03LogH4_exact hBridge32
theorem q11EdgeS004G036082P03LogH2_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 2 4 = q11EdgeS004G036082P03LogH2 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH2 = N3.frac (12115828412986489099138105275812390593566374208292329951693653010931432296032) (60456398564122633474746458636256060554925296463227794178559919200014101964785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH3 = N3.frac (320877704549824153199516739440194195702275273034135) (2241188680872264185448036965999855185442182071513197) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2241188680872264185448036965999855185442182071513197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12091279712824526694949291727251212110985059292645558835711983840002820392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (320877704549824153199516739440194195702275273034135 : Int) * (12091279712824526694949291727251212110985059292645558835711983840002820392957 : Int) = (4909740032392480837762709712235696516262983129354223196333834185722380615 : Int) * 5395029796473287302192081 * 2241188680872264185448036965999855185442182071513197 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH3) = N3.frac (4909740032392480837762709712235696516262983129354223196333834185722380615) (12091279712824526694949291727251212110985059292645558835711983840002820392957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12091279712824526694949291727251212110985059292645558835711983840002820392957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60456398564122633474746458636256060554925296463227794178559919200014101964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12091279712824526694949291727251212110985059292645558835711983840002820392957 + (4909740032392480837762709712235696516262983129354223196333834185722380615 : Int) * 5) * (60456398564122633474746458636256060554925296463227794178559919200014101964785 : Int) = (12115828412986489099138105275812390593566374208292329951693653010931432296032 : Int) * 5 * 12091279712824526694949291727251212110985059292645558835711983840002820392957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH3)) = N3.frac (12115828412986489099138105275812390593566374208292329951693653010931432296032) (60456398564122633474746458636256060554925296463227794178559919200014101964785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60456398564122633474746458636256060554925296463227794178559919200014101964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60456398564122633474746458636256060554925296463227794178559919200014101964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12115828412986489099138105275812390593566374208292329951693653010931432296032 : Int) * 60456398564122633474746458636256060554925296463227794178559919200014101964785 = (12115828412986489099138105275812390593566374208292329951693653010931432296032 : Int) * 60456398564122633474746458636256060554925296463227794178559919200014101964785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH3)) = q11EdgeS004G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 2 3 q11EdgeS004G036082P03LogH3 q11EdgeS004G036082P03LogH2 q11EdgeS004G036082P03LogH3_exact hBridge32
theorem q11EdgeS004G036082P03LogH1_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 1 5 = q11EdgeS004G036082P03LogH1 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH1 = N3.frac (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089) (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH2 = N3.frac (12115828412986489099138105275812390593566374208292329951693653010931432296032) (60456398564122633474746458636256060554925296463227794178559919200014101964785) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60456398564122633474746458636256060554925296463227794178559919200014101964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (12115828412986489099138105275812390593566374208292329951693653010931432296032 : Int) * (326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585 : Int) = (185383923349530904205261337820038603346183420637061644871117207138325057188684480822298171703811168 : Int) * 5395029796473287302192081 * 60456398564122633474746458636256060554925296463227794178559919200014101964785 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH2) = N3.frac (185383923349530904205261337820038603346183420637061644871117207138325057188684480822298171703811168) (326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585 + (185383923349530904205261337820038603346183420637061644871117207138325057188684480822298171703811168 : Int) * 3) * (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 : Int) = (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089 : Int) * 3 * 326164071640906469970906958575075848681873273775747284670767939243563752057321858254583900379567867585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH2)) = N3.frac (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089) (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089 : Int) * 978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 = (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089 : Int) * 978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH2)) = q11EdgeS004G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 1 4 q11EdgeS004G036082P03LogH2 q11EdgeS004G036082P03LogH1 q11EdgeS004G036082P03LogH2_exact hBridge32
theorem q11EdgeS004G036082P03LogH0_exact : hsum (q11EdgeS004G036082P03LogY ^ 2) 0 6 = q11EdgeS004G036082P03LogH0 := by
  have hBridge1 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt2 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge6 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge8 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P03LogH0 = N3.frac (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572) (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P03LogH1 = N3.frac (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089) (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755) := rfl
  have hInt19 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300969692738882640849 : Int) * (326720223410955062683522742588535964491911824037658469605381290864978727228887911697050794894679301089 : Int) * (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) = (1666378745471966725462401141150924678701633231457682137041612006559077298883280388401611340781375308866402294465192640528187 : Int) * 5395029796473287302192081 * 978492214922719409912720875725227546045619821327241854012303817730691256171965574763751701138703602755 := rfl
  have hBridge23 : ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH1) = N3.frac (1666378745471966725462401141150924678701633231457682137041612006559077298883280388401611340781375308866402294465192640528187) (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 + (1666378745471966725462401141150924678701633231457682137041612006559077298883280388401611340781375308866402294465192640528187 : Int) * 1) * (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) = (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572 : Int) * 1 * 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH1)) = N3.frac (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572) (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572 : Int) * 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 = (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572 : Int) * 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P03LogY ^ 2) * q11EdgeS004G036082P03LogH1)) = q11EdgeS004G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 0 5 q11EdgeS004G036082P03LogH1 q11EdgeS004G036082P03LogH0 q11EdgeS004G036082P03LogH1_exact hBridge32
theorem q11EdgeS004G036082P03LogP0_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P03LogP0 := by
  have hBridge1 : q11EdgeS004G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P03LogP1_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P03LogP1 := by
  have hBridge1 : q11EdgeS004G036082P03LogP1 = N3.frac (15300969692738882640849) (5395029796473287302192081) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15300969692738882640849 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 1 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP0 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15300969692738882640849 : Int) * 5395029796473287302192081 = (15300969692738882640849 : Int) * 5395029796473287302192081 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP0 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 0 q11EdgeS004G036082P03LogP0 q11EdgeS004G036082P03LogP1 q11EdgeS004G036082P03LogP0_exact hBridge19
theorem q11EdgeS004G036082P03LogP2_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P03LogP2 := by
  have hBridge1 : q11EdgeS004G036082P03LogP2 = N3.frac (234119673538113816651696887853963992323440801) (29106346504834599811013467090907210200547819110561) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP1 = N3.frac (15300969692738882640849) (5395029796473287302192081) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29106346504834599811013467090907210200547819110561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15300969692738882640849 : Int) * (15300969692738882640849 : Int) * (29106346504834599811013467090907210200547819110561 : Int) = (234119673538113816651696887853963992323440801 : Int) * 5395029796473287302192081 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP1 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (234119673538113816651696887853963992323440801) (29106346504834599811013467090907210200547819110561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29106346504834599811013467090907210200547819110561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29106346504834599811013467090907210200547819110561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234119673538113816651696887853963992323440801 : Int) * 29106346504834599811013467090907210200547819110561 = (234119673538113816651696887853963992323440801 : Int) * 29106346504834599811013467090907210200547819110561 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP1 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 1 q11EdgeS004G036082P03LogP1 q11EdgeS004G036082P03LogP2 q11EdgeS004G036082P03LogP1_exact hBridge19
theorem q11EdgeS004G036082P03LogP3_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P03LogP3 := by
  have hBridge1 : q11EdgeS004G036082P03LogP3 = N3.frac (3582258029280600878092606281726166355914899864158102394409195880049) (157029606660058788246094697756509248194611159644747517346908881038997667441) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP2 = N3.frac (234119673538113816651696887853963992323440801) (29106346504834599811013467090907210200547819110561) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (29106346504834599811013467090907210200547819110561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157029606660058788246094697756509248194611159644747517346908881038997667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234119673538113816651696887853963992323440801 : Int) * (15300969692738882640849 : Int) * (157029606660058788246094697756509248194611159644747517346908881038997667441 : Int) = (3582258029280600878092606281726166355914899864158102394409195880049 : Int) * 29106346504834599811013467090907210200547819110561 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP2 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (3582258029280600878092606281726166355914899864158102394409195880049) (157029606660058788246094697756509248194611159644747517346908881038997667441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157029606660058788246094697756509248194611159644747517346908881038997667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157029606660058788246094697756509248194611159644747517346908881038997667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3582258029280600878092606281726166355914899864158102394409195880049 : Int) * 157029606660058788246094697756509248194611159644747517346908881038997667441 = (3582258029280600878092606281726166355914899864158102394409195880049 : Int) * 157029606660058788246094697756509248194611159644747517346908881038997667441 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP2 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 2 q11EdgeS004G036082P03LogP2 q11EdgeS004G036082P03LogP3 q11EdgeS004G036082P03LogP2_exact hBridge19
theorem q11EdgeS004G036082P03LogP4_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P03LogP4 := by
  have hBridge1 : q11EdgeS004G036082P03LogP4 = N3.frac (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601) (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP3 = N3.frac (3582258029280600878092606281726166355914899864158102394409195880049) (157029606660058788246094697756509248194611159644747517346908881038997667441) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (157029606660058788246094697756509248194611159644747517346908881038997667441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3582258029280600878092606281726166355914899864158102394409195880049 : Int) * (15300969692738882640849 : Int) * (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 : Int) = (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601 : Int) * 157029606660058788246094697756509248194611159644747517346908881038997667441 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP3 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601) (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601 : Int) * 847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 = (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601 : Int) * 847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP3 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 3 q11EdgeS004G036082P03LogP3 q11EdgeS004G036082P03LogP4 q11EdgeS004G036082P03LogP3_exact hBridge19
theorem q11EdgeS004G036082P03LogP5_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P03LogP5 := by
  have hBridge1 : q11EdgeS004G036082P03LogP5 = N3.frac (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249) (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP4 = N3.frac (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601) (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54812021537592990872120940230431498094627004040021137896224266465962633299889135751521601 : Int) * (15300969692738882640849 : Int) * (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 : Int) = (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249 : Int) * 847179406859497324599758333961235970602268243573369570573423218814451304044991839622295845141734721 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP4 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249) (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249 : Int) * 4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 = (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249 : Int) * 4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP4 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 4 q11EdgeS004G036082P03LogP4 q11EdgeS004G036082P03LogP5 q11EdgeS004G036082P03LogP4_exact hBridge19
theorem q11EdgeS004G036082P03LogP6_exact : (q11EdgeS004G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P03LogP6 := by
  have hBridge1 : q11EdgeS004G036082P03LogP6 = N3.frac (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401) (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481) := rfl
  have hBridge2 : q11EdgeS004G036082P03LogP5 = N3.frac (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249) (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401) := rfl
  have hBridge3 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hInt4 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge8 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge10 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge9.trans hBridge8
  have hInt11 : (4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838677080344461243189924128850880920395217648768074298432199952885170379838441955957681931787325432816948479249 : Int) * (15300969692738882640849 : Int) * (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 : Int) = (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401 : Int) * 4570558142965554107743198835605203727725191764920221363913716280821603049335947300934073965785779840062178557932482288944401 * 5395029796473287302192081 := rfl
  have hBridge15 : (q11EdgeS004G036082P03LogP5 * (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401) (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401 : Int) * 24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 = (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401 : Int) * 24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 := rfl
  have hBridge19 : (q11EdgeS004G036082P03LogP5 * (q11EdgeS004G036082P03LogY ^ 2)) = q11EdgeS004G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03LogY ^ 2) 5 q11EdgeS004G036082P03LogP5 q11EdgeS004G036082P03LogP6 q11EdgeS004G036082P03LogP5_exact hBridge19
def q11EdgeS004G036082P03LogPositive : QI := ⟨((219835963283 : Rat) / 274877906944), ((439671926567 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P03LogPositive_exact : logPos q11EdgeS004G036082P03LogArgument q11EdgeS004G036082P03LogK = q11EdgeS004G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P03LogArgument q11EdgeS004G036082P03LogK q11EdgeS004G036082P03LogDown q11EdgeS004G036082P03LogUp q11EdgeS004G036082P03LogY q11EdgeS004G036082P03LogH0 q11EdgeS004G036082P03LogP6 q11EdgeS004G036082P03LogPositive
    q11EdgeS004G036082P03LogDown_exact q11EdgeS004G036082P03LogUp_exact q11EdgeS004G036082P03LogY_exact q11EdgeS004G036082P03LogH0_exact q11EdgeS004G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03LogDown = N3.frac (1223208716233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P03LogUp = N3.frac (611604358117) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082P03LogY = N3.frac (123697088457) (2322720344009) := rfl
  have hBridge7 : q11EdgeS004G036082P03LogH0 = N3.frac (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572) (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385) := rfl
  have hBridge8 : q11EdgeS004G036082P03LogP6 = N3.frac (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401) (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1223208716233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223208716232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2322720344009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2322720344008 rfl
  have hInt15 : (0 : Int) * 2322720344009 ≤ (123697088457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123697088457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123697088457 : Int) * (1761331263787210298206593952849154359852900462725742907243822380122876251293222991248020088168306613732805147098470873884122572 : Int) * (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) = (217871549138766153082522400646263134028371438045802451728379443020855702185482364993032477672267962302804929243384448576282400956514351404 : Int) * 2322720344009 * 1759664885041738331481131551708003435174198829494285225106780768116317173994339710859618476827525238423938744804005681243594385 := rfl
  have hBridge21 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0) = N3.frac (217871549138766153082522400646263134028371438045802451728379443020855702185482364993032477672267962302804929243384448576282400956514351404) (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (217871549138766153082522400646263134028371438045802451728379443020855702185482364993032477672267962302804929243384448576282400956514351404 : Int) * (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) = (435743098277532306165044801292526268056742876091604903456758886041711404370964729986064955344535924605609858486768897152564801913028702808 : Int) * 1 * 4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) = N3.frac (435743098277532306165044801292526268056742876091604903456758886041711404370964729986064955344535924605609858486768897152564801913028702808) (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57274328944842318046263958006611738257938991920466861718603973638604696365691267976405508329410742012771991295834451678233831560767231051725869117453169840860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123697088457 : Int) * (12832572588345334338062114969285132507661574551725452138627141865125646779728736291714030491241490811920301759340808742861075596242401 : Int) * (57274328944842318046263958006611738257938991920466861718603973638604696365691267976405508329410742012771991295834451678233831560767231051725869117453169840860329 : Int) = (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 2322720344009 * 24658297367812779345920966795690342288050230656555703566307150882089975790797335089896785402074934830877477724609172484482423342655705107838831488481 := rfl
  have hBridge31 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) = N3.frac (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257) (57274328944842318046263958006611738257938991920466861718603973638604696365691267976405508329410742012771991295834451678233831560767231051725869117453169840860329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2322720344009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (123697088457 : Int) * (123697088457 : Int) * (5395029796473287302192081 : Int) = (15300969692738882640849 : Int) * 2322720344009 * 2322720344009 := rfl
  have hBridge36 : (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) = N3.frac (15300969692738882640849) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082P03LogY ^ 2) = (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogY) := pow_two q11EdgeS004G036082P03LogY
  have hBridge38 : (q11EdgeS004G036082P03LogY ^ 2) = N3.frac (15300969692738882640849) (5395029796473287302192081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5395029796473287302192081 - (15300969692738882640849 : Int) * 1) * (5395029796473287302192081 : Int) = (5379728826780548419551232 : Int) * 1 * 5395029796473287302192081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2)) = N3.frac (5379728826780548419551232) (5395029796473287302192081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (57274328944842318046263958006611738257938991920466861718603973638604696365691267976405508329410742012771991295834451678233831560767231051725869117453169840860329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5395029796473287302192081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57111891886212936890142941434391440117191911629114884971876725920196314960155707701826110415256709639880583882731922909948561598073924670450191771332883710476288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5379728826780548419551232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 5395029796473287302192081 * (57111891886212936890142941434391440117191911629114884971876725920196314960155707701826110415256709639880583882731922909948561598073924670450191771332883710476288 : Int) = (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 57274328944842318046263958006611738257938991920466861718603973638604696365691267976405508329410742012771991295834451678233831560767231051725869117453169840860329 * (5379728826780548419551232 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))) = N3.frac (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257) (57111891886212936890142941434391440117191911629114884971876725920196314960155707701826110415256709639880583882731922909948561598073924670450191771332883710476288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (57111891886212936890142941434391440117191911629114884971876725920196314960155707701826110415256709639880583882731922909948561598073924670450191771332883710476288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * (28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 : Int) = (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 1 * 57111891886212936890142941434391440117191911629114884971876725920196314960155707701826110415256709639880583882731922909948561598073924670450191771332883710476288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2)))) = N3.frac (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257) (28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G036082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G036082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((611604358117 : Int) * 1099511627776 - (1223208716233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1223208716233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1223208716233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1223208716233 : Int) = (1 : Int) * 1099511627776 * (1223208716233 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) / q11EdgeS004G036082P03LogDown) = N3.frac (1) (1223208716233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((435743098277532306165044801292526268056742876091604903456758886041711404370964729986064955344535924605609858486768897152564801913028702808 : Int) * 28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 - (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465) * (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) = (167441407633879204289449768574634924791440759406100210089780636428828095500791658861420669836723842257610901923776856340702786329848099992061778574507289209857969 : Int) * 4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 * 28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) = N3.frac (167441407633879204289449768574634924791440759406100210089780636428828095500791658861420669836723842257610901923776856340702786329848099992061778574507289209857969) (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((167441407633879204289449768574634924791440759406100210089780636428828095500791658861420669836723842257610901923776856340702786329848099992061778574507289209857969 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920) * (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Int) = (119789356771624979104919256052931924545974314124336701697034670869949977301548800985924511336804740880020283837304477272984551454575714909957159496147643802146741295387984613089 : Int) * 1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogK : Rat) * L2.lo)) = N3.frac (119789356771624979104919256052931924545974314124336701697034670869949977301548800985924511336804740880020283837304477272984551454575714909957159496147643802146741295387984613089) (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((435743098277532306165044801292526268056742876091604903456758886041711404370964729986064955344535924605609858486768897152564801913028702808 : Int) * 28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 + (1587351866591426268878508977316166873855180017544683375170081393831535093131442687540976585823093852710658316759312745075605435290560293311065257 : Int) * 4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465) * (224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560 : Int) = (23920201090554196985450727661646357346775466312065190594226080906285623458534997190040130613631353109290763209157236359016804264892865472665665790877079061005177 : Int) * 4087209427124703895621215552275797710466368836083931313559587829477677485306287441826662621603322016752180746311903737219311948854860789465 * 28555945943106468445071470717195720058595955814557442485938362960098157480077853850913055207628354819940291941365961454974280799036962335225095885666441855238144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) = N3.frac (23920201090554196985450727661646357346775466312065190594226080906285623458534997190040130613631353109290763209157236359016804264892865472665665790877079061005177) (224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1223208716233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23920201090554196985450727661646357346775466312065190594226080906285623458534997190040130613631353109290763209157236359016804264892865472665665790877079061005177 : Int) * 1223208716233 + (1 : Int) * 224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560) * (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) = (167441407635163360123949178096557784601886129659291697345601606870836301431219448869630932131730951972440097930845880054024820650454465004884841920652278736230479 : Int) * 224368146695836537782704412777966371888968224257237048103801423257914094486325994542888290917079930728102293825018268574797920563861846919625753387379186005442560 * 1223208716233 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) / q11EdgeS004G036082P03LogDown)) = N3.frac (167441407635163360123949178096557784601886129659291697345601606870836301431219448869630932131730951972440097930845880054024820650454465004884841920652278736230479) (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((167441407635163360123949178096557784601886129659291697345601606870836301431219448869630932131730951972440097930845880054024820650454465004884841920652278736230479 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920) * (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Int) = (119789356771747445748831570138777272482120506783966261391233636706647447515167499103277536864416606083556261586508024104918407501002630354602721552697862618408976009296337875231 : Int) * 1570577026870855764478930889445764603222777569800659336726609962805398661404281961800218036419559515096716056775127880023585443947032928437380273711654302038097920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) / q11EdgeS004G036082P03LogDown)) + ((q11EdgeS004G036082P03LogK : Rat) * L2.hi)) = N3.frac (119789356771747445748831570138777272482120506783966261391233636706647447515167499103277536864416606083556261586508024104918407501002630354602721552697862618408976009296337875231) (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (879343853132 : Int) * 149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 ≤ (119789356771624979104919256052931924545974314124336701697034670869949977301548800985924511336804740880020283837304477272984551454575714909957159496147643802146741295387984613089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101436098428883559487685683701725395769035713046566041228702639381701211438678838098739377219163510588107014308206676793049125373791018923328513526598101162001803409527945560064 rfl
  have hInt114 : (119789356771624979104919256052931924545974314124336701697034670869949977301548800985924511336804740880020283837304477272984551454575714909957159496147643802146741295387984613089 : Int) * 1099511627776 < ((879343853132 : Int)+1) * 149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48345798817558831381352982970577289322247853409337902474625489700539719252494902459905683932298998099552826921721137692842735964541436562719257327555942229998196590472054439935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogK : Rat) * L2.lo))) = N3.frac (879343853132) 1099511627776 := root129_rdn_cert (879343853132 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((879343853134 : Int)-1) * 149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 < (119789356771747445748831570138777272482120506783966261391233636706647447515167499103277536864416606083556261586508024104918407501002630354602721552697862618408976009296337875231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86307700178733390157438927298605110171952047125527809048423780936629491148276867843097459939037447906955637810520821878474893196415323609233996429917608134748965550918002016255 rfl
  have hInt118 : (119789356771747445748831570138777272482120506783966261391233636706647447515167499103277536864416606083556261586508024104918407501002630354602721552697862618408976009296337875231 : Int) * 1099511627776 ≤ (879343853134 : Int) * 149781897246442390869038666672302685091283566455903943703328129082240930691173740558645061151462508687659841229927814485891861338332455486047770854154043392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63474197067709000711599739373697574919331519330376134654904348145611439542896872715547601212425060780704203419406992607416968141917131876813774424236435257251034449081997983744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) / q11EdgeS004G036082P03LogDown)) + ((q11EdgeS004G036082P03LogK : Rat) * L2.hi))) = N3.frac (879343853134) 1099511627776 := root129_rup_cert (879343853134 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082P03LogPositive.lo = N3.frac (219835963283) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G036082P03LogPositive.hi = N3.frac (439671926567) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (879343853132 : Int) * 274877906944 = (219835963283 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogK : Rat) * L2.lo))) = q11EdgeS004G036082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (879343853134 : Int) * 549755813888 = (439671926567 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P03LogY * q11EdgeS004G036082P03LogP6) / ((1 : Rat) - (q11EdgeS004G036082P03LogY ^ 2))))) + ((q11EdgeS004G036082P03LogUp - q11EdgeS004G036082P03LogDown) / q11EdgeS004G036082P03LogDown)) + ((q11EdgeS004G036082P03LogK : Rat) * L2.hi))) = q11EdgeS004G036082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082P03LogValue : QI := ⟨((219835963283 : Rat) / 274877906944), ((439671926567 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P03LogValue_exact : logI q11EdgeS004G036082P03LogArgument = q11EdgeS004G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P03LogArgument q11EdgeS004G036082P03LogK q11EdgeS004G036082P03LogPositive q11EdgeS004G036082P03LogValue q11EdgeS004G036082P03LogK_exact q11EdgeS004G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03LogArgument = N3.frac (1517835646088696638681661980239721) (682172191784934858340518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt7 : (0 : Int) * 682172191784934858340518025000000 < (1517835646088696638681661980239721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1517835646088696638681661980239720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P03LogPositive.lo = N3.frac (219835963283) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G036082P03LogPositive.hi = N3.frac (439671926567) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082P03LogValue.lo = N3.frac (219835963283) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G036082P03LogValue.hi = N3.frac (439671926567) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (219835963283 : Int) * 274877906944 = (219835963283 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G036082P03LogPositive.lo = q11EdgeS004G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (439671926567 : Int) * 549755813888 = (439671926567 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082P03LogPositive.hi = q11EdgeS004G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P03AtanMagnitude : Rat := ((28516271087681811 : Rat) / 26545393750000000)
def q11EdgeS004G036082P03AtanReduced : Rat := ((26545393750000000 : Rat) / 28516271087681811)
def q11EdgeS004G036082P03AtanRatio : Rat := ((20632761736954567 : Rat) / 193701265600727244)
def q11EdgeS004G036082P03AtanDown : Rat := ((14639786537 : Rat) / 137438953472)
def q11EdgeS004G036082P03AtanUp : Rat := ((117118292297 : Rat) / 1099511627776)
def q11EdgeS004G036082P03AtanIndex : Nat := 3
theorem q11EdgeS004G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P03AtanArgument = q11EdgeS004G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P03AtanArgument = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (0 : Int) * 26545393750000000 ≤ (28516271087681811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28516271087681811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P03AtanMagnitude = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28516271087681811 : Int) * 26545393750000000 = (28516271087681811 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P03AtanArgument = q11EdgeS004G036082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P03AtanMagnitude = q11EdgeS004G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P03AtanMagnitude = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (1 : Int) * 26545393750000000 < (28516271087681811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970877337681810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26545393750000000 * (28516271087681811 : Int) = (26545393750000000 : Int) * 1 * (28516271087681811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082P03AtanMagnitude) = N3.frac (26545393750000000) (28516271087681811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082P03AtanReduced = N3.frac (26545393750000000) (28516271087681811) := rfl
  have hInt14 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26545393750000000 : Int) * 28516271087681811 = (26545393750000000 : Int) * 28516271087681811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082P03AtanMagnitude) = q11EdgeS004G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082P03AtanIndex_exact : atIdx q11EdgeS004G036082P03AtanReduced = q11EdgeS004G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P03AtanReduced = N3.frac (26545393750000000) (28516271087681811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (28516271087681811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28516271087681810 rfl
  have hInt12 : (1 : Int) * 28516271087681811 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183846878912318189 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (28516271087681811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28516271087681810 rfl
  have hInt24 : (3 : Int) * 28516271087681811 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126814336736954567 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (28516271087681811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28516271087681810 rfl
  have hInt36 : (5 : Int) * 28516271087681811 ≤ (26545393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69781794561590945 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P03AtanIndex]
theorem q11EdgeS004G036082P03AtanRatio_exact : (q11EdgeS004G036082P03AtanReduced - (q11EdgeS004G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P03AtanReduced * ((q11EdgeS004G036082P03AtanIndex : Rat) / 4)) = q11EdgeS004G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P03AtanReduced = N3.frac (26545393750000000) (28516271087681811) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114065084350727244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26545393750000000 : Int) * 4 - (3 : Int) * 28516271087681811) * (114065084350727244 : Int) = (20632761736954567 : Int) * 28516271087681811 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P03AtanReduced - ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (20632761736954567) (114065084350727244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28516271087681811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9505423695893937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26545393750000000 : Int) * (3 : Int) * (9505423695893937 : Int) = (6636348437500000 : Int) * 28516271087681811 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P03AtanReduced * ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6636348437500000) (9505423695893937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9505423695893937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9505423695893937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9505423695893937 + (6636348437500000 : Int) * 1) * (9505423695893937 : Int) = (16141772133393937 : Int) * 1 * 9505423695893937 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P03AtanReduced * ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16141772133393937) (9505423695893937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114065084350727244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9505423695893937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193701265600727244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16141772133393937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20632761736954567 : Int) * 9505423695893937 * (193701265600727244 : Int) = (20632761736954567 : Int) * 114065084350727244 * (16141772133393937 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P03AtanReduced - ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P03AtanReduced * ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20632761736954567) (193701265600727244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P03AtanRatio = N3.frac (20632761736954567) (193701265600727244) := rfl
  have hInt35 : (193701265600727244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (193701265600727244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20632761736954567 : Int) * 193701265600727244 = (20632761736954567 : Int) * 193701265600727244 := rfl
  have hBridge38 : ((q11EdgeS004G036082P03AtanReduced - ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P03AtanReduced * ((q11EdgeS004G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P03AtanDown_exact : rdn q11EdgeS004G036082P03AtanRatio = q11EdgeS004G036082P03AtanDown := by
  have hBridge1 : q11EdgeS004G036082P03AtanRatio = N3.frac (20632761736954567) (193701265600727244) := rfl
  have hInt2 : 0 < (193701265600727244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117118292296 : Int) * 193701265600727244 ≤ (20632761736954567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182181702164740768 rfl
  have hInt4 : (20632761736954567 : Int) * 1099511627776 < ((117118292296 : Int)+1) * 193701265600727244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11519563435986475 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P03AtanRatio) = N3.frac (117118292296) 1099511627776 := root129_rdn_cert (117118292296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117118292296 : Int) * 137438953472 = (14639786537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P03AtanRatio) = q11EdgeS004G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P03AtanUp_exact : rup q11EdgeS004G036082P03AtanRatio = q11EdgeS004G036082P03AtanUp := by
  have hBridge1 : q11EdgeS004G036082P03AtanRatio = N3.frac (20632761736954567) (193701265600727244) := rfl
  have hInt2 : 0 < (193701265600727244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117118292297 : Int)-1) * 193701265600727244 < (20632761736954567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182181702164740767 rfl
  have hInt4 : (20632761736954567 : Int) * 1099511627776 ≤ (117118292297 : Int) * 193701265600727244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11519563435986476 rfl
  have hBridge5 : (rup q11EdgeS004G036082P03AtanRatio) = N3.frac (117118292297) 1099511627776 := root129_rup_cert (117118292297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P03AtanUp = N3.frac (117118292297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117118292297 : Int) * 1099511627776 = (117118292297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P03AtanRatio) = q11EdgeS004G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P03AtanH0 : Rat := ((8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G036082P03AtanH1 : Rat := ((146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G036082P03AtanH2 : Rat := ((4633287517357352377182668698440791190147096614051146127017475143737397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G036082P03AtanH3 : Rat := ((35015543339487348453641284614135770174595531295 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G036082P03AtanH4 : Rat := ((205855215097624051331303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P03AtanP1 : Rat := ((214323349848926452369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G036082P03AtanP2 : Rat := ((45934498290465322373502249093816025712161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G036082P03AtanP3 : Rat := ((9844835547242313334528252305574052913556239311372724470559409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G036082P03AtanP4 : Rat := ((2109978133196761623640092129533374331909306372981242561953366980602853867223289921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G036082P03AtanP5 : Rat := ((452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G036082P03AtanP6 : Rat := ((96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G036082P03AtanH6_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 6 0 = q11EdgeS004G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P03AtanH5_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 5 1 = q11EdgeS004G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-214323349848926452369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH6)) = q11EdgeS004G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 5 0 q11EdgeS004G036082P03AtanH6 q11EdgeS004G036082P03AtanH5 q11EdgeS004G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34c0c2de806d2da7 : q11EdgeS004G036082P03AtanH4 = N3.frac (205855215097624051331303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanH4_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 4 2 = q11EdgeS004G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH4 = N3.frac (205855215097624051331303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34c0c2de806d2da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-214323349848926452369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-214323349848926452369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH5) = N3.frac (-214323349848926452369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-214323349848926452369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205855215097624051331303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH5)) = N3.frac (205855215097624051331303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205855215097624051331303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205855215097624051331303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH5)) = q11EdgeS004G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 4 1 q11EdgeS004G036082P03AtanH5 q11EdgeS004G036082P03AtanH4 q11EdgeS004G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97cae6bad01ca350 : q11EdgeS004G036082P03AtanH3 = N3.frac (35015543339487348453641284614135770174595531295) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanH3_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 3 3 = q11EdgeS004G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH3 = N3.frac (35015543339487348453641284614135770174595531295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_97cae6bad01ca350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH4 = N3.frac (205855215097624051331303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34c0c2de806d2da7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-214323349848926452369 : Int) * (205855215097624051331303 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-44119579283594086078756161391319207268206807 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH4) = N3.frac (-44119579283594086078756161391319207268206807) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-44119579283594086078756161391319207268206807 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35015543339487348453641284614135770174595531295 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH4)) = N3.frac (35015543339487348453641284614135770174595531295) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35015543339487348453641284614135770174595531295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35015543339487348453641284614135770174595531295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH4)) = q11EdgeS004G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 3 2 q11EdgeS004G036082P03AtanH4 q11EdgeS004G036082P03AtanH3 q11EdgeS004G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31cb6ad670c8535d : q11EdgeS004G036082P03AtanH2 = N3.frac (4633287517357352377182668698440791190147096614051146127017475143737397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanH2_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 2 4 = q11EdgeS004G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH2 = N3.frac (4633287517357352377182668698440791190147096614051146127017475143737397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31cb6ad670c8535d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH3 = N3.frac (35015543339487348453641284614135770174595531295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_97cae6bad01ca350
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-214323349848926452369 : Int) * (35015543339487348453641284614135770174595531295 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7504648545299193448678333077071964812107731430801611066745066387855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH3) = N3.frac (-7504648545299193448678333077071964812107731430801611066745066387855) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7504648545299193448678333077071964812107731430801611066745066387855 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4633287517357352377182668698440791190147096614051146127017475143737397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH3)) = N3.frac (4633287517357352377182668698440791190147096614051146127017475143737397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4633287517357352377182668698440791190147096614051146127017475143737397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4633287517357352377182668698440791190147096614051146127017475143737397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH3)) = q11EdgeS004G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 2 3 q11EdgeS004G036082P03AtanH3 q11EdgeS004G036082P03AtanH2 q11EdgeS004G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91c7bd8d730ec2fb : q11EdgeS004G036082P03AtanH1 = N3.frac (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanH1_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 1 5 = q11EdgeS004G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH1 = N3.frac (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_91c7bd8d730ec2fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH2 = N3.frac (4633287517357352377182668698440791190147096614051146127017475143737397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31cb6ad670c8535d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-214323349848926452369 : Int) * (4633287517357352377182668698440791190147096614051146127017475143737397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-993021701533243726166649403787613167321225095799086131062696133057414738223179782964543493 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH2) = N3.frac (-993021701533243726166649403787613167321225095799086131062696133057414738223179782964543493) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-993021701533243726166649403787613167321225095799086131062696133057414738223179782964543493 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH2)) = N3.frac (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH2)) = q11EdgeS004G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 1 4 q11EdgeS004G036082P03AtanH2 q11EdgeS004G036082P03AtanH1 q11EdgeS004G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c339ebde0ae47548 : q11EdgeS004G036082P03AtanH0 = N3.frac (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanH0_exact : hsum (-q11EdgeS004G036082P03AtanDown ^ 2) 0 6 = q11EdgeS004G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge8 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (-214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P03AtanH0 = N3.frac (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c339ebde0ae47548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P03AtanH1 = N3.frac (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_91c7bd8d730ec2fb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-214323349848926452369 : Int) * (146055512840112470626336773728264372833581649571960686961733692554711985338442688694649454587 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-31303106775795794605592232155068633082458394454554240725002933192422975306384129633530602996883876857602684066603 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH1) = N3.frac (-31303106775795794605592232155068633082458394454554240725002933192422975306384129633530602996883876857602684066603) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-31303106775795794605592232155068633082458394454554240725002933192422975306384129633530602996883876857602684066603 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH1)) = N3.frac (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P03AtanDown ^ 2)) * q11EdgeS004G036082P03AtanH1)) = q11EdgeS004G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P03AtanDown ^ 2) 0 5 q11EdgeS004G036082P03AtanH1 q11EdgeS004G036082P03AtanH0 q11EdgeS004G036082P03AtanH1_exact hBridge33
theorem q11EdgeS004G036082P03AtanP0_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e91b26a36c37c068 : q11EdgeS004G036082P03AtanP1 = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP1_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP1 = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e91b26a36c37c068
  have hBridge2 : q11EdgeS004G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP0 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214323349848926452369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (214323349848926452369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP0 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 0 q11EdgeS004G036082P03AtanP0 q11EdgeS004G036082P03AtanP1 q11EdgeS004G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2072399ed03f653f : q11EdgeS004G036082P03AtanP2 = N3.frac (45934498290465322373502249093816025712161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP2_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP2 = N3.frac (45934498290465322373502249093816025712161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2072399ed03f653f
  have hBridge2 : q11EdgeS004G036082P03AtanP1 = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e91b26a36c37c068
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214323349848926452369 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (45934498290465322373502249093816025712161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP1 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (45934498290465322373502249093816025712161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45934498290465322373502249093816025712161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (45934498290465322373502249093816025712161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP1 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 1 q11EdgeS004G036082P03AtanP1 q11EdgeS004G036082P03AtanP2 q11EdgeS004G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94a304f15d40c3cd : q11EdgeS004G036082P03AtanP3 = N3.frac (9844835547242313334528252305574052913556239311372724470559409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP3_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP3 = N3.frac (9844835547242313334528252305574052913556239311372724470559409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_94a304f15d40c3cd
  have hBridge2 : q11EdgeS004G036082P03AtanP2 = N3.frac (45934498290465322373502249093816025712161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2072399ed03f653f
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45934498290465322373502249093816025712161 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9844835547242313334528252305574052913556239311372724470559409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP2 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (9844835547242313334528252305574052913556239311372724470559409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9844835547242313334528252305574052913556239311372724470559409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9844835547242313334528252305574052913556239311372724470559409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP2 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 2 q11EdgeS004G036082P03AtanP2 q11EdgeS004G036082P03AtanP3 q11EdgeS004G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94a98ad76cfdf9a2 : q11EdgeS004G036082P03AtanP4 = N3.frac (2109978133196761623640092129533374331909306372981242561953366980602853867223289921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP4_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP4 = N3.frac (2109978133196761623640092129533374331909306372981242561953366980602853867223289921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_94a98ad76cfdf9a2
  have hBridge2 : q11EdgeS004G036082P03AtanP3 = N3.frac (9844835547242313334528252305574052913556239311372724470559409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_94a304f15d40c3cd
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9844835547242313334528252305574052913556239311372724470559409 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2109978133196761623640092129533374331909306372981242561953366980602853867223289921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP3 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (2109978133196761623640092129533374331909306372981242561953366980602853867223289921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2109978133196761623640092129533374331909306372981242561953366980602853867223289921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2109978133196761623640092129533374331909306372981242561953366980602853867223289921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP3 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 3 q11EdgeS004G036082P03AtanP3 q11EdgeS004G036082P03AtanP4 q11EdgeS004G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b297b39e9fbd45d3 : q11EdgeS004G036082P03AtanP5 = N3.frac (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP5_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP5 = N3.frac (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b297b39e9fbd45d3
  have hBridge2 : q11EdgeS004G036082P03AtanP4 = N3.frac (2109978133196761623640092129533374331909306372981242561953366980602853867223289921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_94a98ad76cfdf9a2
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2109978133196761623640092129533374331909306372981242561953366980602853867223289921 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP4 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP4 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 4 q11EdgeS004G036082P03AtanP4 q11EdgeS004G036082P03AtanP5 q11EdgeS004G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_61bec29ffc2d84ff : q11EdgeS004G036082P03AtanP6 = N3.frac (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanP6_exact : (q11EdgeS004G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P03AtanP6 = N3.frac (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_61bec29ffc2d84ff
  have hBridge2 : q11EdgeS004G036082P03AtanP5 = N3.frac (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b297b39e9fbd45d3
  have hBridge3 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14639786537 : Int) * (14639786537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (214323349848926452369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P03AtanDown ^ 2) = (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanDown) := pow_two q11EdgeS004G036082P03AtanDown
  have hBridge10 : (q11EdgeS004G036082P03AtanDown ^ 2) = N3.frac (214323349848926452369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452217581614714278324114310066282369686525989097835993529674555409362205438822797085465110407284272849 : Int) * (214323349848926452369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P03AtanP5 * (q11EdgeS004G036082P03AtanDown ^ 2)) = N3.frac (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P03AtanP5 * (q11EdgeS004G036082P03AtanDown ^ 2)) = q11EdgeS004G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P03AtanDown ^ 2) 5 q11EdgeS004G036082P03AtanP5 q11EdgeS004G036082P03AtanP6 q11EdgeS004G036082P03AtanP5_exact hBridge19
def q11EdgeS004G036082P03AtanSeries : QI := ⟨((29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823 : Rat) / (45045 * 2 ^ 481)), ((29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G036082P03AtanShifted : QI := ⟨((20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G036082P03AtanPositive : QI := ⟨((22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G036082P03AtanValue : QI := ⟨((225723384897 : Rat) / 274877906944), ((451446769795 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_961d1e1e46160a06 : q11EdgeS004G036082P03AtanSeries.lo = N3.frac (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e640d4016ef543 : q11EdgeS004G036082P03AtanSeries.hi = N3.frac (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanSeries_exact : atser q11EdgeS004G036082P03AtanRatio = q11EdgeS004G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P03AtanRatio q11EdgeS004G036082P03AtanDown q11EdgeS004G036082P03AtanUp q11EdgeS004G036082P03AtanH0 q11EdgeS004G036082P03AtanP6 q11EdgeS004G036082P03AtanSeries
    q11EdgeS004G036082P03AtanDown_exact q11EdgeS004G036082P03AtanUp_exact q11EdgeS004G036082P03AtanH0_exact q11EdgeS004G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03AtanDown = N3.frac (14639786537) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G036082P03AtanUp = N3.frac (117118292297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P03AtanH0 = N3.frac (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c339ebde0ae47548
  have hBridge7 : q11EdgeS004G036082P03AtanP6 = N3.frac (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_61bec29ffc2d84ff
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (14639786537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14639786537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14639786537 : Int) * (8301701743719008311262747242148985433970843398279989991723778600359299799244264965126627635112017044492187720377557 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (121535141421886962186215472545246595904455455632674726437332515376308780563722993010921577752725055614871259790460079525550109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) = N3.frac (121535141421886962186215472545246595904455455632674726437332515376308780563722993010921577752725055614871259790460079525550109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14639786537 : Int) * (96920786952245859067610397299490485439467487501578753330966862437563632474471692081033915678549368424408189746389398429281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) = N3.frac (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat)) = N3.frac (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121535141421886962186215472545246595904455455632674726437332515376308780563722993010921577752725055614871259790460079525550109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) - ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat))) = N3.frac (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121535141421886962186215472545246595904455455632674726437332515376308780563722993010921577752725055614871259790460079525550109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1418899631978934189492002067146301965696310651974828399259932577906575069780586673915529831791220263549503918441732959484516930389897 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29844540873765062290853391648938061489490060719749791389324270560036529738141450980755641093067696741550996495850982695016216245203051126493377822033 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) + ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat))) = N3.frac (29844540873765062290853391648938061489490060719749791389324270560036529738141450980755641093067696741550996495850982695016216245203051126493377822033) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117118292297 : Int) * 137438953472 - (14639786537 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G036082P03AtanUp - q11EdgeS004G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((29844540873765062290853391648938061489490060719749791389324270560036529738141450980755641093067696741550996495850982695016216245203051126493377822033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) + ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P03AtanUp - q11EdgeS004G036082P03AtanDown)) = N3.frac (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P03AtanSeries.lo = N3.frac (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_961d1e1e46160a06
  have hBridge52 : q11EdgeS004G036082P03AtanSeries.hi = N3.frac (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2e640d4016ef543
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) - ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat))) = q11EdgeS004G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanH0) + ((q11EdgeS004G036082P03AtanDown * q11EdgeS004G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P03AtanUp - q11EdgeS004G036082P03AtanDown)) = q11EdgeS004G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c242c2d93c2c55a : q11EdgeS004G036082P03AtanShifted.lo = N3.frac (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd270a22e4446dc2 : q11EdgeS004G036082P03AtanShifted.hi = N3.frac (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanShifted_exact : atanS q11EdgeS004G036082P03AtanReduced = q11EdgeS004G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P03AtanReduced q11EdgeS004G036082P03AtanRatio q11EdgeS004G036082P03AtanIndex q11EdgeS004G036082P03AtanSeries q11EdgeS004G036082P03AtanShifted
    q11EdgeS004G036082P03AtanIndex_exact q11EdgeS004G036082P03AtanRatio_exact q11EdgeS004G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P03AtanSeries.lo = N3.frac (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_961d1e1e46160a06
  have hBridge9 : q11EdgeS004G036082P03AtanSeries.hi = N3.frac (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2e640d4016ef543
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (29844540873755229316403777635004881915164736847127515956506084999229658405376558415522061627417462119816683339424584632861415035793823424165775835823 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P03AtanSeries.lo) = N3.frac (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (29844540874020847059102576120694266887351897940452602132231772450859808847689043923982734916944480146858820556871955724592421401335989143136822721873 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P03AtanSeries.hi) = N3.frac (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P03AtanShifted.lo = N3.frac (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c242c2d93c2c55a
  have hBridge21 : q11EdgeS004G036082P03AtanShifted.hi = N3.frac (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd270a22e4446dc2
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P03AtanSeries.lo) = q11EdgeS004G036082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P03AtanSeries.hi) = q11EdgeS004G036082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1a9ad5ac5d5b04f5 : q11EdgeS004G036082P03AtanPositive.lo = N3.frac (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c9bd11646adec6c : q11EdgeS004G036082P03AtanPositive.hi = N3.frac (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P03AtanPositive_exact : atanP q11EdgeS004G036082P03AtanMagnitude = q11EdgeS004G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P03AtanMagnitude q11EdgeS004G036082P03AtanReduced q11EdgeS004G036082P03AtanShifted q11EdgeS004G036082P03AtanPositive
    q11EdgeS004G036082P03AtanReduced_exact q11EdgeS004G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03AtanMagnitude = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (1 : Int) * 26545393750000000 < (28516271087681811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970877337681810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082P03AtanShifted.lo = N3.frac (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c242c2d93c2c55a
  have hBridge24 : q11EdgeS004G036082P03AtanShifted.hi = N3.frac (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd270a22e4446dc2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (20105525595477224776903181404690477914785356298920594948141612101008151033385876908911101803515061040316594473780015467352249163051438160492462569616975897112130177 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P03AtanShifted.hi) = N3.frac (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (20105525595451893494956995642992007540457474563332792773744088348957480629591265268080744916701201986537109191428296461442062855738769050992750789624019060256886143 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P03AtanShifted.lo) = N3.frac (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082P03AtanPositive.lo = N3.frac (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a9ad5ac5d5b04f5
  have hBridge46 : q11EdgeS004G036082P03AtanPositive.hi = N3.frac (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c9bd11646adec6c
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P03AtanShifted.hi) = q11EdgeS004G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P03AtanShifted.lo) = q11EdgeS004G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082P03AtanValue_exact : atanI q11EdgeS004G036082P03AtanArgument = q11EdgeS004G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P03AtanArgument q11EdgeS004G036082P03AtanMagnitude q11EdgeS004G036082P03AtanPositive q11EdgeS004G036082P03AtanValue
    q11EdgeS004G036082P03AtanMagnitude_exact q11EdgeS004G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03AtanArgument = N3.frac (28516271087681811) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (0 : Int) * 26545393750000000 ≤ (28516271087681811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28516271087681811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P03AtanPositive.lo = N3.frac (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a9ad5ac5d5b04f5
  have hBridge10 : q11EdgeS004G036082P03AtanPositive.hi = N3.frac (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c9bd11646adec6c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (902893539588 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3815613844301327822957050458450542748812638542166121325887559051141238278935202343627581763855149845247486136692978090191224629988973182224006810653690956211027968 rfl
  have hInt13 : (22024766423915751822240128441177653567434245183894322447098619182729619601566120094840876001161887525088654819905928189267369424558677368398400076565773814591606143 : Int) * 1099511627776 < ((902893539588 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23005363070864357842666432668386839804754409213331548941303512506156443524794111002914621836550542415665295409396911689533936744002714747238777189346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P03AtanPositive.lo) = N3.frac (902893539588) 1099511627776 := root129_rdn_cert (902893539588 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((902893539590 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4846676122889030169574873632918579127009191540360664743561974644399068538240200751851902025483346647128586889530290209771391427907960796768991846758311186527158271 rfl
  have hInt17 : (22024766423941083104320419087451952370090244335116311534263978173557778356696687093457721296994393145600851120259675656482119639601795926796737663428689091094164097 : Int) * 1099511627776 ≤ (902893539590 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21974300792276655496048609493918803426557856215137005523629096912898613265489112594690301574922345613784194656559599569953769946083727132693792153241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G036082P03AtanPositive.hi) = N3.frac (902893539590) 1099511627776 := root129_rup_cert (902893539590 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P03AtanValue.lo = N3.frac (225723384897) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G036082P03AtanValue.hi = N3.frac (451446769795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902893539588 : Int) * 274877906944 = (225723384897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P03AtanPositive.lo) = q11EdgeS004G036082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (902893539590 : Int) * 549755813888 = (451446769795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P03AtanPositive.hi) = q11EdgeS004G036082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P03 : EV := ⟨⟨((197236107247 : Rat) / 1099511627776), ((49309026813 : Rat) / 274877906944)⟩, ⟨((219835963283 : Rat) / 549755813888), ((439671926567 : Rat) / 1099511627776)⟩, ⟨((225723384897 : Rat) / 274877906944), ((451446769795 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G036082P03AtU_exact : edge q11EdgeS004G036082P03U q11EdgeS004G036082Y = q11EdgeS004G036082P03 := by
  refine q11Edge082_exact q11EdgeS004G036082P03U q11EdgeS004G036082Y q11EdgeS004G036082P03LogArgument q11EdgeS004G036082P03AtanArgument q11EdgeS004G036082P03LogValue q11EdgeS004G036082P03AtanValue q11EdgeS004G036082P03
    q11EdgeS004G036082P03LogArgument_exact q11EdgeS004G036082P03AtanArgument_exact q11EdgeS004G036082P03LogValue_exact q11EdgeS004G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P03U = N3.frac (28516271087681811) (26118426288445000) := rfl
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
  have hInt18 : (0 : Int) * 26118426288445000 ≤ (28516271087681811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28516271087681811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P03LogValue.lo = N3.frac (219835963283) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G036082P03LogValue.hi = N3.frac (439671926567) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (219835963283 : Int) * (549755813888 : Int) = (219835963283 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) = N3.frac (219835963283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (439671926567 : Int) * (1099511627776 : Int) = (439671926567 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) = N3.frac (439671926567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P03AtanValue.lo = N3.frac (225723384897) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G036082P03AtanValue.hi = N3.frac (451446769795) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((219835963283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-329919850605 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-329919850605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28516271087681811 : Int) * (-329919850605 : Int) * (2871751340335563204984832000 : Int) = (-1881616779411932788179169131 : Int) * 26118426288445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1881616779411932788179169131) (2871751340335563204984832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (225723384897 : Int) * (89742229385486350155776 : Int) = (74898951633420852421875 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.lo) = N3.frac (74898951633420852421875) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2871751340335563204984832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1881616779411932788179169131 : Int) * 89742229385486350155776 + (74898951633420852421875 : Int) * 2871751340335563204984832000) * (2871751340335563204984832000 : Int) = (515149672857534489320830869 : Int) * 2871751340335563204984832000 * 89742229385486350155776 := rfl
  have hBridge57 : ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.lo)) = N3.frac (515149672857534489320830869) (2871751340335563204984832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((439671926567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-659839701209 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-659839701209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (28516271087681811 : Int) * (-659839701209 : Int) * (28717513403355632049848320000 : Int) = (-18816167794090811610704009499 : Int) * 26118426288445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (-18816167794090811610704009499) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (451446769795 : Int) * (179484458770972700311552 : Int) = (149797903267173522265625 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.hi) = N3.frac (149797903267173522265625) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18816167794090811610704009499 : Int) * 179484458770972700311552 + (149797903267173522265625 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (5151496728656951951795990501 : Int) * 28717513403355632049848320000 * 179484458770972700311552 := rfl
  have hBridge77 : ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.hi)) = N3.frac (5151496728656951951795990501) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2871751340335563204984832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (197236107247 : Int) * 2871751340335563204984832000 ≤ (515149672857534489320830869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2720490432672268118701113344 rfl
  have hInt80 : (515149672857534489320830869 : Int) * 1099511627776 < ((197236107247 : Int)+1) * 2871751340335563204984832000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151260907663295086283718655 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.lo))) = N3.frac (197236107247) 1099511627776 := root129_rdn_cert (197236107247 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((197236107252 : Int)-1) * 28717513403355632049848320000 < (5151496728656951951795990501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2062760539053580622575435775 rfl
  have hInt84 : (5151496728656951951795990501 : Int) * 1099511627776 ≤ (197236107252 : Int) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26654752864302051427272884224 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.hi))) = N3.frac (197236107252) 1099511627776 := root129_rup_cert (197236107252 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P03.g.lo = N3.frac (197236107247) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (197236107247 : Int) * 1099511627776 = (197236107247 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.lo))) = q11EdgeS004G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P03.g.hi = N3.frac (49309026813) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (197236107252 : Int) * 274877906944 = (49309026813 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P03AtanValue.hi))) = q11EdgeS004G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P03.l.lo = N3.frac (219835963283) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (219835963283 : Int) * 549755813888 = (219835963283 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.lo) = q11EdgeS004G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P03.l.hi = N3.frac (439671926567) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (439671926567 : Int) * 1099511627776 = (439671926567 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P03LogValue.hi) = q11EdgeS004G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P03.a.lo = N3.frac (225723384897) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (225723384897 : Int) * 274877906944 = (225723384897 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G036082P03AtanValue.lo = q11EdgeS004G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P03.a.hi = N3.frac (451446769795) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (451446769795 : Int) * 549755813888 = (451446769795 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G036082P03AtanValue.hi = q11EdgeS004G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P03_exact : edge (q11EdgeS004G036082X - pinnedEdge 3) q11EdgeS004G036082Y = q11EdgeS004G036082P03 := by
  rw [q11EdgeS004G036082P03U_exact]
  exact q11EdgeS004G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
