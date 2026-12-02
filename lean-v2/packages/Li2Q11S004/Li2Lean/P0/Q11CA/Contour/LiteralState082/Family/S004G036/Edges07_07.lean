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
def q11EdgeS004G036082P07U : Rat := ((15457057943459311 : Rat) / 26118426288445000)
def q11EdgeS004G036082P07LogArgument : Rat := ((943578569609997647230925512594721 : Rat) / 682172191784934858340518025000000)
def q11EdgeS004G036082P07AtanArgument : Rat := ((15457057943459311 : Rat) / 26545393750000000)
theorem q11EdgeS004G036082P07U_exact : q11EdgeS004G036082X - pinnedEdge 7 = q11EdgeS004G036082P07U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (36 : Int) * 3264803286055625) * (26118426288445000 : Int) = (15457057943459311 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 7) = N3.frac (15457057943459311) (26118426288445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P07U = N3.frac (15457057943459311) (26118426288445000) := rfl
  have hInt9 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15457057943459311 : Int) * 26118426288445000 = (15457057943459311 : Int) * 26118426288445000 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 7) = q11EdgeS004G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P07LogArgument_exact : q11EdgeS004G036082P07U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P07LogArgument := by
  have hBridge1 : q11EdgeS004G036082P07U = N3.frac (15457057943459311) (26118426288445000) := rfl
  have hInt2 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15457057943459311 : Int) * (15457057943459311 : Int) * (682172191784934858340518025000000 : Int) = (238920640267458584730925512594721 : Int) * 26118426288445000 * 26118426288445000 := rfl
  have hBridge6 : (q11EdgeS004G036082P07U * q11EdgeS004G036082P07U) = N3.frac (238920640267458584730925512594721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07U ^ 2) = (q11EdgeS004G036082P07U * q11EdgeS004G036082P07U) := pow_two q11EdgeS004G036082P07U
  have hBridge8 : (q11EdgeS004G036082P07U ^ 2) = N3.frac (238920640267458584730925512594721) (682172191784934858340518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((238920640267458584730925512594721 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 682172191784934858340518025000000) * (682172191784934858340518025000000 : Int) = (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P07U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P07LogArgument = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := rfl
  have hInt23 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 = (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P07U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P07AtanArgument_exact : q11EdgeS004G036082P07U / q11EdgeS004G036082Y = q11EdgeS004G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P07U = N3.frac (15457057943459311) (26118426288445000) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15457057943459311 : Int) * 5223685257689 * (26545393750000000 : Int) = (15457057943459311 : Int) * 26118426288445000 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P07U / q11EdgeS004G036082Y) = N3.frac (15457057943459311) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P07AtanArgument = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hInt10 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15457057943459311 : Int) * 26545393750000000 = (15457057943459311 : Int) * 26545393750000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P07U / q11EdgeS004G036082Y) = q11EdgeS004G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P07LogK : Int := 1
def q11EdgeS004G036082P07LogDown : Rat := ((190105156275 : Rat) / 274877906944)
def q11EdgeS004G036082P07LogUp : Rat := ((760420625101 : Rat) / 1099511627776)
def q11EdgeS004G036082P07LogY : Rat := ((-84772750669 : Rat) / 464983063219)
theorem q11EdgeS004G036082P07LogK_exact : logRed q11EdgeS004G036082P07LogArgument = q11EdgeS004G036082P07LogK := by
  have hBridge1 : q11EdgeS004G036082P07LogArgument = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := rfl
  have hInt2 : (682172191784934858340518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-90665977774469032150160990404319 : Int) * 943578569609997647230925512594721 + (125408913835784753062517404793063 : Int) * 682172191784934858340518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P07LogArgument.num = (943578569609997647230925512594721 : Int) ∧ q11EdgeS004G036082P07LogArgument.den = (682172191784934858340518025000000 : Nat) := N3.canonical hInt2 (-90665977774469032150160990404319) (125408913835784753062517404793063) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 943578569609997647230925512594721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (943578569609997647230925512594721 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 943578569609997647230925512594721 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 109 ≤ 682172191784934858340518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (682172191784934858340518025000000 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 682172191784934858340518025000000 = 109 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (943578569609997647230925512594721 : Int) * 1 * (682172191784934858340518025000000 : Int) = (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P07LogArgument / pow2z (0 : Int)) = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 682172191784934858340518025000000 < (943578569609997647230925512594721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102046941690253508330704437784162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 109 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 943578569609997647230925512594721 : Int) - (Nat.log2 682172191784934858340518025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G036082P07LogDown_exact : rdn (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK) = q11EdgeS004G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogArgument = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943578569609997647230925512594721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK) = N3.frac (943578569609997647230925512594721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (760420625100 : Int) * 1364344383569869716681036050000000 ≤ (943578569609997647230925512594721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 563739106251798863394021094570496 rfl
  have hInt18 : (943578569609997647230925512594721 : Int) * 1099511627776 < ((760420625100 : Int)+1) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800605277318070853287014955429503 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK)) = N3.frac (760420625100) 1099511627776 := root129_rdn_cert (760420625100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P07LogDown = N3.frac (190105156275) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760420625100 : Int) * 274877906944 = (190105156275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK)) = q11EdgeS004G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P07LogUp_exact : rup (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK) = q11EdgeS004G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogArgument = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943578569609997647230925512594721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (943578569609997647230925512594721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK) = N3.frac (943578569609997647230925512594721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((760420625101 : Int)-1) * 1364344383569869716681036050000000 < (943578569609997647230925512594721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563739106251798863394021094570495 rfl
  have hInt18 : (943578569609997647230925512594721 : Int) * 1099511627776 ≤ (760420625101 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800605277318070853287014955429504 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK)) = N3.frac (760420625101) 1099511627776 := root129_rup_cert (760420625101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P07LogUp = N3.frac (760420625101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760420625101 : Int) * 1099511627776 = (760420625101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P07LogArgument / pow2z q11EdgeS004G036082P07LogK)) = q11EdgeS004G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P07LogY_exact : logCoordinate q11EdgeS004G036082P07LogDown = q11EdgeS004G036082P07LogY := by
  have hBridge1 : q11EdgeS004G036082P07LogDown = N3.frac (190105156275) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((190105156275 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-84772750669 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P07LogDown - (1 : Rat)) = N3.frac (-84772750669) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((190105156275 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (464983063219 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P07LogDown + (1 : Rat)) = N3.frac (464983063219) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-84772750669 : Int) * 274877906944 * (464983063219 : Int) = (-84772750669 : Int) * 274877906944 * (464983063219 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P07LogDown - (1 : Rat)) / (q11EdgeS004G036082P07LogDown + (1 : Rat))) = N3.frac (-84772750669) (464983063219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P07LogDown = ((q11EdgeS004G036082P07LogDown - (1 : Rat)) / (q11EdgeS004G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P07LogDown = N3.frac (-84772750669) (464983063219) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt23 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-84772750669 : Int) * 464983063219 = (-84772750669 : Int) * 464983063219 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P07LogDown = q11EdgeS004G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P07LogH0 : Rat := ((1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508 : Rat) / 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465)
def q11EdgeS004G036082P07LogH1 : Rat := ((2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763 : Rat) / 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065)
def q11EdgeS004G036082P07LogH2 : Rat := ((7174865597052878063072521751116362778335245412298721470754830319895749728 : Rat) / 35020798510905963473054653380606587955155139561287392529285261241154849665)
def q11EdgeS004G036082P07LogH3 : Rat := ((4750791424517466684567225648121032762266177044319 : Rat) / 32395282495859264229313698852912744996169250386053)
def q11EdgeS004G036082P07LogH4 : Rat := ((2442979513189666016589620 : Rat) / 21404715658971930513554139)
def q11EdgeS004G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P07LogP1 : Rat := ((7186419255988439947561 : Rat) / 216209249080524550641961)
def q11EdgeS004G036082P07LogP2 : Rat := ((51644621722841442769104134904044392429848721 : Rat) / 46746439387964306247205914650667741697213925521)
def q11EdgeS004G036082P07LogP3 : Rat := ((371139904017266624815403551341153072868142994351698630156402919481 : Rat) / 10107012557260018318341891307534368818226591503979045462997189391386681)
def q11EdgeS004G036082P07LogP4 : Rat := ((2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841 : Rat) / 2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441)
def q11EdgeS004G036082P07LogP5 : Rat := ((19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801 : Rat) / 472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801)
def q11EdgeS004G036082P07LogP6 : Rat := ((137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361 : Rat) / 102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761)
theorem q11EdgeS004G036082P07LogH6_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 6 0 = q11EdgeS004G036082P07LogH6 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P07LogH5_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 5 1 = q11EdgeS004G036082P07LogH5 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 216209249080524550641961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH6)) = q11EdgeS004G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 5 0 q11EdgeS004G036082P07LogH6 q11EdgeS004G036082P07LogH5 q11EdgeS004G036082P07LogH6_exact hBridge32
theorem q11EdgeS004G036082P07LogH4_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 4 2 = q11EdgeS004G036082P07LogH4 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH4 = N3.frac (2442979513189666016589620) (21404715658971930513554139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2378301739885770057061571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (1 : Int) * (2378301739885770057061571 : Int) = (7186419255988439947561 : Int) * 216209249080524550641961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH5) = N3.frac (7186419255988439947561) (2378301739885770057061571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2378301739885770057061571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21404715658971930513554139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2378301739885770057061571 + (7186419255988439947561 : Int) * 9) * (21404715658971930513554139 : Int) = (2442979513189666016589620 : Int) * 9 * 2378301739885770057061571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH5)) = N3.frac (2442979513189666016589620) (21404715658971930513554139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21404715658971930513554139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21404715658971930513554139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2442979513189666016589620 : Int) * 21404715658971930513554139 = (2442979513189666016589620 : Int) * 21404715658971930513554139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH5)) = q11EdgeS004G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 4 1 q11EdgeS004G036082P07LogH5 q11EdgeS004G036082P07LogH4 q11EdgeS004G036082P07LogH5_exact hBridge32
theorem q11EdgeS004G036082P07LogH3_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 3 3 = q11EdgeS004G036082P07LogH3 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH3 = N3.frac (4750791424517466684567225648121032762266177044319) (32395282495859264229313698852912744996169250386053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH4 = N3.frac (2442979513189666016589620) (21404715658971930513554139) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21404715658971930513554139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4627897499408466318473385550416106428024178626579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (2442979513189666016589620 : Int) * (4627897499408466318473385550416106428024178626579 : Int) = (17556275015571480870548585386418047748856916820 : Int) * 216209249080524550641961 * 21404715658971930513554139 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH4) = N3.frac (17556275015571480870548585386418047748856916820) (4627897499408466318473385550416106428024178626579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4627897499408466318473385550416106428024178626579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32395282495859264229313698852912744996169250386053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4627897499408466318473385550416106428024178626579 + (17556275015571480870548585386418047748856916820 : Int) * 7) * (32395282495859264229313698852912744996169250386053 : Int) = (4750791424517466684567225648121032762266177044319 : Int) * 7 * 4627897499408466318473385550416106428024178626579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH4)) = N3.frac (4750791424517466684567225648121032762266177044319) (32395282495859264229313698852912744996169250386053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32395282495859264229313698852912744996169250386053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32395282495859264229313698852912744996169250386053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4750791424517466684567225648121032762266177044319 : Int) * 32395282495859264229313698852912744996169250386053 = (4750791424517466684567225648121032762266177044319 : Int) * 32395282495859264229313698852912744996169250386053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH4)) = q11EdgeS004G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 3 2 q11EdgeS004G036082P07LogH4 q11EdgeS004G036082P07LogH3 q11EdgeS004G036082P07LogH4_exact hBridge32
theorem q11EdgeS004G036082P07LogH2_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 2 4 = q11EdgeS004G036082P07LogH2 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH2 = N3.frac (7174865597052878063072521751116362778335245412298721470754830319895749728) (35020798510905963473054653380606587955155139561287392529285261241154849665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH3 = N3.frac (4750791424517466684567225648121032762266177044319) (32395282495859264229313698852912744996169250386053) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32395282495859264229313698852912744996169250386053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7004159702181192694610930676121317591031027912257478505857052248230969933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (4750791424517466684567225648121032762266177044319 : Int) * (7004159702181192694610930676121317591031027912257478505857052248230969933 : Int) = (34141178974337073692318214999009037460843500008248592979555614332955959 : Int) * 216209249080524550641961 * 32395282495859264229313698852912744996169250386053 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH3) = N3.frac (34141178974337073692318214999009037460843500008248592979555614332955959) (7004159702181192694610930676121317591031027912257478505857052248230969933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7004159702181192694610930676121317591031027912257478505857052248230969933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35020798510905963473054653380606587955155139561287392529285261241154849665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7004159702181192694610930676121317591031027912257478505857052248230969933 + (34141178974337073692318214999009037460843500008248592979555614332955959 : Int) * 5) * (35020798510905963473054653380606587955155139561287392529285261241154849665 : Int) = (7174865597052878063072521751116362778335245412298721470754830319895749728 : Int) * 5 * 7004159702181192694610930676121317591031027912257478505857052248230969933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH3)) = N3.frac (7174865597052878063072521751116362778335245412298721470754830319895749728) (35020798510905963473054653380606587955155139561287392529285261241154849665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35020798510905963473054653380606587955155139561287392529285261241154849665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35020798510905963473054653380606587955155139561287392529285261241154849665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7174865597052878063072521751116362778335245412298721470754830319895749728 : Int) * 35020798510905963473054653380606587955155139561287392529285261241154849665 = (7174865597052878063072521751116362778335245412298721470754830319895749728 : Int) * 35020798510905963473054653380606587955155139561287392529285261241154849665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH3)) = q11EdgeS004G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 2 3 q11EdgeS004G036082P07LogH3 q11EdgeS004G036082P07LogH2 q11EdgeS004G036082P07LogH3_exact hBridge32
theorem q11EdgeS004G036082P07LogH1_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 1 5 = q11EdgeS004G036082P07LogH1 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH1 = N3.frac (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763) (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH2 = N3.frac (7174865597052878063072521751116362778335245412298721470754830319895749728) (35020798510905963473054653380606587955155139561287392529285261241154849665) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35020798510905963473054653380606587955155139561287392529285261241154849665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (7174865597052878063072521751116362778335245412298721470754830319895749728 : Int) * (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) = (51561592285789797940139644522436477866007193993920688031525046070176874714445420356131100013408 : Int) * 216209249080524550641961 * 35020798510905963473054653380606587955155139561287392529285261241154849665 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH2) = N3.frac (51561592285789797940139644522436477866007193993920688031525046070176874714445420356131100013408) (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 + (51561592285789797940139644522436477866007193993920688031525046070176874714445420356131100013408 : Int) * 3) * (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) = (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763 : Int) * 3 * 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH2)) = N3.frac (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763) (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763 : Int) * 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 = (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763 : Int) * 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH2)) = q11EdgeS004G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 1 4 q11EdgeS004G036082P07LogH2 q11EdgeS004G036082P07LogH1 q11EdgeS004G036082P07LogH2_exact hBridge32
theorem q11EdgeS004G036082P07LogH0_exact : hsum (q11EdgeS004G036082P07LogY ^ 2) 0 6 = q11EdgeS004G036082P07LogH0 := by
  have hBridge1 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt2 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge6 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge8 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P07LogH0 = N3.frac (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508) (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P07LogH1 = N3.frac (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763) (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065) := rfl
  have hInt19 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186419255988439947561 : Int) * (2575501775033566709721452303595812428613174182003257426552921743309033947163273062431059165277763 : Int) * (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) = (18508635549933630913526681618696919798237035376894681587314723933257362750290516382029015165930823447031405491719386043 : Int) * 216209249080524550641961 * 7571820548243330735343937977220127852241500964028010215564190091716571217346482926224784195793065 := rfl
  have hBridge23 : ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH1) = N3.frac (18508635549933630913526681618696919798237035376894681587314723933257362750290516382029015165930823447031405491719386043) (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 + (18508635549933630913526681618696919798237035376894681587314723933257362750290516382029015165930823447031405491719386043 : Int) * 1) * (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) = (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508 : Int) * 1 * 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH1)) = N3.frac (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508) (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508 : Int) * 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 = (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508 : Int) * 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P07LogY ^ 2) * q11EdgeS004G036082P07LogH1)) = q11EdgeS004G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 0 5 q11EdgeS004G036082P07LogH1 q11EdgeS004G036082P07LogH0 q11EdgeS004G036082P07LogH1_exact hBridge32
theorem q11EdgeS004G036082P07LogP0_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P07LogP0 := by
  have hBridge1 : q11EdgeS004G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P07LogP1_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P07LogP1 := by
  have hBridge1 : q11EdgeS004G036082P07LogP1 = N3.frac (7186419255988439947561) (216209249080524550641961) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7186419255988439947561 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 1 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP0 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7186419255988439947561 : Int) * 216209249080524550641961 = (7186419255988439947561 : Int) * 216209249080524550641961 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP0 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 0 q11EdgeS004G036082P07LogP0 q11EdgeS004G036082P07LogP1 q11EdgeS004G036082P07LogP0_exact hBridge19
theorem q11EdgeS004G036082P07LogP2_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P07LogP2 := by
  have hBridge1 : q11EdgeS004G036082P07LogP2 = N3.frac (51644621722841442769104134904044392429848721) (46746439387964306247205914650667741697213925521) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP1 = N3.frac (7186419255988439947561) (216209249080524550641961) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46746439387964306247205914650667741697213925521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7186419255988439947561 : Int) * (7186419255988439947561 : Int) * (46746439387964306247205914650667741697213925521 : Int) = (51644621722841442769104134904044392429848721 : Int) * 216209249080524550641961 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP1 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (51644621722841442769104134904044392429848721) (46746439387964306247205914650667741697213925521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46746439387964306247205914650667741697213925521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46746439387964306247205914650667741697213925521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51644621722841442769104134904044392429848721 : Int) * 46746439387964306247205914650667741697213925521 = (51644621722841442769104134904044392429848721 : Int) * 46746439387964306247205914650667741697213925521 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP1 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 1 q11EdgeS004G036082P07LogP1 q11EdgeS004G036082P07LogP2 q11EdgeS004G036082P07LogP1_exact hBridge19
theorem q11EdgeS004G036082P07LogP3_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P07LogP3 := by
  have hBridge1 : q11EdgeS004G036082P07LogP3 = N3.frac (371139904017266624815403551341153072868142994351698630156402919481) (10107012557260018318341891307534368818226591503979045462997189391386681) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP2 = N3.frac (51644621722841442769104134904044392429848721) (46746439387964306247205914650667741697213925521) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (46746439387964306247205914650667741697213925521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10107012557260018318341891307534368818226591503979045462997189391386681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51644621722841442769104134904044392429848721 : Int) * (7186419255988439947561 : Int) * (10107012557260018318341891307534368818226591503979045462997189391386681 : Int) = (371139904017266624815403551341153072868142994351698630156402919481 : Int) * 46746439387964306247205914650667741697213925521 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP2 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (371139904017266624815403551341153072868142994351698630156402919481) (10107012557260018318341891307534368818226591503979045462997189391386681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10107012557260018318341891307534368818226591503979045462997189391386681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10107012557260018318341891307534368818226591503979045462997189391386681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371139904017266624815403551341153072868142994351698630156402919481 : Int) * 10107012557260018318341891307534368818226591503979045462997189391386681 = (371139904017266624815403551341153072868142994351698630156402919481 : Int) * 10107012557260018318341891307534368818226591503979045462997189391386681 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP2 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 2 q11EdgeS004G036082P07LogP2 q11EdgeS004G036082P07LogP3 q11EdgeS004G036082P07LogP2_exact hBridge19
theorem q11EdgeS004G036082P07LogP4_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P07LogP4 := by
  have hBridge1 : q11EdgeS004G036082P07LogP4 = N3.frac (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841) (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP3 = N3.frac (371139904017266624815403551341153072868142994351698630156402919481) (10107012557260018318341891307534368818226591503979045462997189391386681) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (10107012557260018318341891307534368818226591503979045462997189391386681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371139904017266624815403551341153072868142994351698630156402919481 : Int) * (7186419255988439947561 : Int) * (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 : Int) = (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841 : Int) * 10107012557260018318341891307534368818226591503979045462997189391386681 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP3 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841) (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841 : Int) * 2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 = (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841 : Int) * 2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP3 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 3 q11EdgeS004G036082P07LogP3 q11EdgeS004G036082P07LogP4 q11EdgeS004G036082P07LogP3_exact hBridge19
theorem q11EdgeS004G036082P07LogP5_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P07LogP5 := by
  have hBridge1 : q11EdgeS004G036082P07LogP5 = N3.frac (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801) (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP4 = N3.frac (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841) (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2667166952895386232306898497824536464354743405269464550917540115279543441615186945335841 : Int) * (7186419255988439947561 : Int) * (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 : Int) = (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801 : Int) * 2185229595452620702840963341189070087226984405202888951100776361245763699089894062402535121441 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP4 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801) (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801 : Int) * 472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 = (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801 : Int) * 472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP4 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 4 q11EdgeS004G036082P07LogP4 q11EdgeS004G036082P07LogP5 q11EdgeS004G036082P07LogP4_exact hBridge19
theorem q11EdgeS004G036082P07LogP6_exact : (q11EdgeS004G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P07LogP6 := by
  have hBridge1 : q11EdgeS004G036082P07LogP6 = N3.frac (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361) (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761) := rfl
  have hBridge2 : q11EdgeS004G036082P07LogP5 = N3.frac (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801) (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801) := rfl
  have hBridge3 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hInt4 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge8 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge10 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge9.trans hBridge8
  have hInt11 : (472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19167379949223415983568546158677096574136783653618683429459898313463312462414373578672257053407425451573833801 : Int) * (7186419255988439947561 : Int) * (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 : Int) = (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361 : Int) * 472466849901349568466433355178331744199944791949118602100199007617713088889246033638852093256965949516225725645385801 * 216209249080524550641961 := rfl
  have hBridge15 : (q11EdgeS004G036082P07LogP5 * (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361) (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361 : Int) * 102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 = (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361 : Int) * 102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 := rfl
  have hBridge19 : (q11EdgeS004G036082P07LogP5 * (q11EdgeS004G036082P07LogY ^ 2)) = q11EdgeS004G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07LogY ^ 2) 5 q11EdgeS004G036082P07LogP5 q11EdgeS004G036082P07LogP6 q11EdgeS004G036082P07LogP5_exact hBridge19
def q11EdgeS004G036082P07LogPositive : QI := ⟨((178339427523 : Rat) / 549755813888), ((356678856167 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082P07LogPositive_exact : logPos q11EdgeS004G036082P07LogArgument q11EdgeS004G036082P07LogK = q11EdgeS004G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P07LogArgument q11EdgeS004G036082P07LogK q11EdgeS004G036082P07LogDown q11EdgeS004G036082P07LogUp q11EdgeS004G036082P07LogY q11EdgeS004G036082P07LogH0 q11EdgeS004G036082P07LogP6 q11EdgeS004G036082P07LogPositive
    q11EdgeS004G036082P07LogDown_exact q11EdgeS004G036082P07LogUp_exact q11EdgeS004G036082P07LogY_exact q11EdgeS004G036082P07LogH0_exact q11EdgeS004G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07LogDown = N3.frac (190105156275) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082P07LogUp = N3.frac (760420625101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P07LogY = N3.frac (-84772750669) (464983063219) := rfl
  have hBridge7 : q11EdgeS004G036082P07LogH0 = N3.frac (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508) (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465) := rfl
  have hBridge8 : q11EdgeS004G036082P07LogP6 = N3.frac (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361) (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (190105156275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190105156274 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (464983063219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464983063218 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-84772750669 : Int) * 1 < (0 : Int) * 464983063219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84772750668 rfl
  have hBridge16 : q11EdgeS004G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P07LogY) = N3.frac (84772750669) (464983063219) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84772750669) (464983063219))
  have hInt18 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-84772750669 : Int) * (1655606270458109885649718257311616413451045739480590637864504285328633215751528022940651518301317838520753544852981186508 : Int) * (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) = (-140350297571578329745187666897174844454853518310302839708543292385446258325455968544514363345373907539041844039819682385190470773852 : Int) * 464983063219 * 1637097634908176254736191575692919493652808704103695956277189561395375853001237506558622503135387015073722139361261800465 := rfl
  have hBridge22 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0) = N3.frac (-140350297571578329745187666897174844454853518310302839708543292385446258325455968544514363345373907539041844039819682385190470773852) (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140350297571578329745187666897174844454853518310302839708543292385446258325455968544514363345373907539041844039819682385190470773852 : Int) * (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) = (-280700595143156659490375333794349688909707036620605679417086584770892516650911937089028726690747815078083688079639364770380941547704 : Int) * 1 * 761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) = N3.frac (-280700595143156659490375333794349688909707036620605679417086584770892516650911937089028726690747815078083688079639364770380941547704) (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47498811696144785181813377138113648892476573581459852563695158801540551825433786588742662612738212135165770390183117566181394061542532166504083454814659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84772750669 : Int) * (137744828353945882953083919864545155150602914375006052208644100927119975947488186985179786626472155295042817271397895282180169309361 : Int) * (47498811696144785181813377138113648892476573581459852563695158801540551825433786588742662612738212135165770390183117566181394061542532166504083454814659 : Int) = (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 464983063219 * 102151702832611695066130647254631373839335525884832868406901007102766732967922902750476197259649272290381423545720816522877383262952064195761 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) = N3.frac (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509) (47498811696144785181813377138113648892476573581459852563695158801540551825433786588742662612738212135165770390183117566181394061542532166504083454814659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (464983063219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-84772750669 : Int) * (-84772750669 : Int) * (216209249080524550641961 : Int) = (7186419255988439947561 : Int) * 464983063219 * 464983063219 := rfl
  have hBridge37 : (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) = N3.frac (7186419255988439947561) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P07LogY ^ 2) = (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogY) := pow_two q11EdgeS004G036082P07LogY
  have hBridge39 : (q11EdgeS004G036082P07LogY ^ 2) = N3.frac (7186419255988439947561) (216209249080524550641961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 216209249080524550641961 - (7186419255988439947561 : Int) * 1) * (216209249080524550641961 : Int) = (209022829824536110694400 : Int) * 1 * 216209249080524550641961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2)) = N3.frac (209022829824536110694400) (216209249080524550641961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47498811696144785181813377138113648892476573581459852563695158801540551825433786588742662612738212135165770390183117566181394061542532166504083454814659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (216209249080524550641961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (45920033838761757877041030277249614948607044962330288128717989494116593072941646209516495260390664994814706445451109403827662906179470389083670944153600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (209022829824536110694400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 216209249080524550641961 * (45920033838761757877041030277249614948607044962330288128717989494116593072941646209516495260390664994814706445451109403827662906179470389083670944153600 : Int) = (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 47498811696144785181813377138113648892476573581459852563695158801540551825433786588742662612738212135165770390183117566181394061542532166504083454814659 * (209022829824536110694400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))) = N3.frac (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509) (45920033838761757877041030277249614948607044962330288128717989494116593072941646209516495260390664994814706445451109403827662906179470389083670944153600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45920033838761757877041030277249614948607044962330288128717989494116593072941646209516495260390664994814706445451109403827662906179470389083670944153600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * (22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 : Int) = (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 1 * 45920033838761757877041030277249614948607044962330288128717989494116593072941646209516495260390664994814706445451109403827662906179470389083670944153600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2)))) = N3.frac (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509) (22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((760420625101 : Int) * 274877906944 - (190105156275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (760420625100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (190105156275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (760420625100 : Int) = (1 : Int) * 1099511627776 * (190105156275 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) / q11EdgeS004G036082P07LogDown) = N3.frac (1) (760420625100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-280700595143156659490375333794349688909707036620605679417086584770892516650911937089028726690747815078083688079639364770380941547704 : Int) * 22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 - (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835) * (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) = (-1955761093705856910548766438325458193725942502071089976529841199642623991148677505967079423482929623364597569868956693263511392277711009060950554950111499 : Int) * 761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 * 22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) = N3.frac (-1955761093705856910548766438325458193725942502071089976529841199642623991148677505967079423482929623364597569868956693263511392277711009060950554950111499) (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1955761093705856910548766438325458193725942502071089976529841199642623991148677505967079423482929623364597569868956693263511392277711009060950554950111499 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) * (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Int) = (32816465487313174813849292662194408820043041265297215503070637073945839236794185578981989399105703867003161528157217999627012417964104746204111313577111667355187590497 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogK : Rat) * L2.lo)) = N3.frac (32816465487313174813849292662194408820043041265297215503070637073945839236794185578981989399105703867003161528157217999627012417964104746204111313577111667355187590497) (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-280700595143156659490375333794349688909707036620605679417086584770892516650911937089028726690747815078083688079639364770380941547704 : Int) * 22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 + (11677007989993256017900840563310262690673982005337144029249383134452413461245693112117496849824544655897712880227540681847630891598665980712509 : Int) * 761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835) * (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) = (-1955761088311079219171882158055269853476601138979710290064080658129408983031662486871569205684646078745657938844213342598387597264105537142366871860932341 : Int) * 761222673068183900715993215607716008647841418897162321569191093713952932110340470397381894504957686146056247472257524045226858596835 * 22960016919380878938520515138624807474303522481165144064358994747058296536470823104758247630195332497407353222725554701913831453089735194541835472076800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) = N3.frac (-1955761088311079219171882158055269853476601138979710290064080658129408983031662486871569205684646078745657938844213342598387597264105537142366871860932341) (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760420625100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1955761088311079219171882158055269853476601138979710290064080658129408983031662486871569205684646078745657938844213342598387597264105537142366871860932341 : Int) * 760420625100 + (1 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) * (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) = (-1955761088304104442668838851747666862873522702665260941637077887871610345914487235624001801772577787842359132717576235692211962633568613446208529942834933 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 * 760420625100 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) / q11EdgeS004G036082P07LogDown)) = N3.frac (-1955761088304104442668838851747666862873522702665260941637077887871610345914487235624001801772577787842359132717576235692211962633568613446208529942834933) (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1955761088304104442668838851747666862873522702665260941637077887871610345914487235624001801772577787842359132717576235692211962633568613446208529942834933 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800) * (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Int) = (32816465590343426657973730957294970226888478093964882232412667131169403261014789486178951530801958514438113164547056778660683381987542222379116655544509258563438856863 : Int) * 5303763908376983034798238997022330526564113693149148278866927786570466499924760137199155202575121806901098594449603136142095065663728829939163994049740800 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) / q11EdgeS004G036082P07LogDown)) + ((q11EdgeS004G036082P07LogK : Rat) * L2.hi)) = N3.frac (32816465590343426657973730957294970226888478093964882232412667131169403261014789486178951530801958514438113164547056778660683381987542222379116655544509258563438856863) (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (356678855046 : Int) * 101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 ≤ (32816465487313174813849292662194408820043041265297215503070637073945839236794185578981989399105703867003161528157217999627012417964104746204111313577111667355187590497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26477937269561581303885287091548718630982248472593365287962042159305274160570565469800038190692422183462274000670051479124196518613971492913748334223748385191778844672 rfl
  have hInt115 : (32816465487313174813849292662194408820043041265297215503070637073945839236794185578981989399105703867003161528157217999627012417964104746204111313577111667355187590497 : Int) * 1099511627776 < ((356678855046 : Int)+1) * 101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74683331124469619768773995535982915252763206184945015885494679844068186607647668348238047795924128393722376314607107947414176773617184473638299281776251614808221155327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogK : Rat) * L2.lo))) = N3.frac (356678855046) 1099511627776 := root129_rdn_cert (356678855046 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((356678856167 : Int)-1) * 101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 < (32816465590343426657973730957294970226888478093964882232412667131169403261014789486178951530801958514438113164547056778660683381987542222379116655544509258563438856863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8817251259103351273177262308189605562238498948339940686632705795978505476026164130723564583964432539480432931771435722342982863860630746689270246189524869685799026687 rfl
  have hInt119 : (32816465590343426657973730957294970226888478093964882232412667131169403261014789486178951530801958514438113164547056778660683381987542222379116655544509258563438856863 : Int) * 1099511627776 ≤ (356678856167 : Int) * 101161268394031201072659282627531633883745454657538381173456722003373460768218233818038085986616550577184650315277159426538373292231155966552047616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92344017134927849799482020319342028321506955709198440486824016207394955292192069687314521402652118037704217383505723704195390428370525219862777369810475130314200973312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) / q11EdgeS004G036082P07LogDown)) + ((q11EdgeS004G036082P07LogK : Rat) * L2.hi))) = N3.frac (356678856167) 1099511627776 := root129_rup_cert (356678856167 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P07LogPositive.lo = N3.frac (178339427523) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082P07LogPositive.hi = N3.frac (356678856167) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (356678855046 : Int) * 549755813888 = (178339427523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogK : Rat) * L2.lo))) = q11EdgeS004G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (356678856167 : Int) * 1099511627776 = (356678856167 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P07LogY * q11EdgeS004G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P07LogY) * q11EdgeS004G036082P07LogP6) / ((1 : Rat) - (q11EdgeS004G036082P07LogY ^ 2))))) + ((q11EdgeS004G036082P07LogUp - q11EdgeS004G036082P07LogDown) / q11EdgeS004G036082P07LogDown)) + ((q11EdgeS004G036082P07LogK : Rat) * L2.hi))) = q11EdgeS004G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P07LogValue : QI := ⟨((178339427523 : Rat) / 549755813888), ((356678856167 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082P07LogValue_exact : logI q11EdgeS004G036082P07LogArgument = q11EdgeS004G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P07LogArgument q11EdgeS004G036082P07LogK q11EdgeS004G036082P07LogPositive q11EdgeS004G036082P07LogValue q11EdgeS004G036082P07LogK_exact q11EdgeS004G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07LogArgument = N3.frac (943578569609997647230925512594721) (682172191784934858340518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt7 : (0 : Int) * 682172191784934858340518025000000 < (943578569609997647230925512594721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943578569609997647230925512594720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P07LogPositive.lo = N3.frac (178339427523) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082P07LogPositive.hi = N3.frac (356678856167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G036082P07LogValue.lo = N3.frac (178339427523) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082P07LogValue.hi = N3.frac (356678856167) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (178339427523 : Int) * 549755813888 = (178339427523 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082P07LogPositive.lo = q11EdgeS004G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (356678856167 : Int) * 1099511627776 = (356678856167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G036082P07LogPositive.hi = q11EdgeS004G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P07AtanMagnitude : Rat := ((15457057943459311 : Rat) / 26545393750000000)
def q11EdgeS004G036082P07AtanReduced : Rat := ((15457057943459311 : Rat) / 26545393750000000)
def q11EdgeS004G036082P07AtanRatio : Rat := ((4368722136918622 : Rat) / 68547845443459311)
def q11EdgeS004G036082P07AtanDown : Rat := ((70074569915 : Rat) / 1099511627776)
def q11EdgeS004G036082P07AtanUp : Rat := ((17518642479 : Rat) / 274877906944)
def q11EdgeS004G036082P07AtanIndex : Nat := 2
theorem q11EdgeS004G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P07AtanArgument = q11EdgeS004G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P07AtanArgument = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (0 : Int) * 26545393750000000 ≤ (15457057943459311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15457057943459311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P07AtanMagnitude = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15457057943459311 : Int) * 26545393750000000 = (15457057943459311 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P07AtanArgument = q11EdgeS004G036082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P07AtanMagnitude = q11EdgeS004G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P07AtanMagnitude = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (15457057943459311 : Int) * 1 ≤ (1 : Int) * 26545393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11088335806540689 rfl
  have hBridge6 : q11EdgeS004G036082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P07AtanReduced = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15457057943459311 : Int) * 26545393750000000 = (15457057943459311 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P07AtanMagnitude = q11EdgeS004G036082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P07AtanIndex_exact : atIdx q11EdgeS004G036082P07AtanReduced = q11EdgeS004G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P07AtanReduced = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt12 : (1 : Int) * 26545393750000000 ≤ (15457057943459311 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97111069797674488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt24 : (3 : Int) * 26545393750000000 ≤ (15457057943459311 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44020282297674488 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (15457057943459311 : Int) * 8 < (5 : Int) * 26545393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9070505202325511 rfl
  have hBridge37 : q11EdgeS004G036082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G036082P07AtanIndex]
theorem q11EdgeS004G036082P07AtanRatio_exact : (q11EdgeS004G036082P07AtanReduced - (q11EdgeS004G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P07AtanReduced * ((q11EdgeS004G036082P07AtanIndex : Rat) / 4)) = q11EdgeS004G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P07AtanReduced = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G036082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15457057943459311 : Int) * 2 - (1 : Int) * 26545393750000000) * (26545393750000000 : Int) = (2184361068459311 : Int) * 26545393750000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G036082P07AtanReduced - ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2184361068459311) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15457057943459311 : Int) * (1 : Int) * (53090787500000000 : Int) = (15457057943459311 : Int) * 26545393750000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G036082P07AtanReduced * ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (15457057943459311) (53090787500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 53090787500000000 + (15457057943459311 : Int) * 1) * (53090787500000000 : Int) = (68547845443459311 : Int) * 1 * 53090787500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P07AtanReduced * ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (68547845443459311) (53090787500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (53090787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68547845443459311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68547845443459311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2184361068459311 : Int) * 53090787500000000 * (68547845443459311 : Int) = (4368722136918622 : Int) * 26545393750000000 * (68547845443459311 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P07AtanReduced - ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P07AtanReduced * ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4368722136918622) (68547845443459311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P07AtanRatio = N3.frac (4368722136918622) (68547845443459311) := rfl
  have hInt35 : (68547845443459311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (68547845443459311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4368722136918622 : Int) * 68547845443459311 = (4368722136918622 : Int) * 68547845443459311 := rfl
  have hBridge38 : ((q11EdgeS004G036082P07AtanReduced - ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P07AtanReduced * ((q11EdgeS004G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P07AtanDown_exact : rdn q11EdgeS004G036082P07AtanRatio = q11EdgeS004G036082P07AtanDown := by
  have hBridge1 : q11EdgeS004G036082P07AtanRatio = N3.frac (4368722136918622) (68547845443459311) := rfl
  have hInt2 : 0 < (68547845443459311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70074569915 : Int) * 68547845443459311 ≤ (4368722136918622 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14135551939616107 rfl
  have hInt4 : (4368722136918622 : Int) * 1099511627776 < ((70074569915 : Int)+1) * 68547845443459311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54412293503843203 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P07AtanRatio) = N3.frac (70074569915) 1099511627776 := root129_rdn_cert (70074569915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70074569915 : Int) * 1099511627776 = (70074569915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P07AtanRatio) = q11EdgeS004G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P07AtanUp_exact : rup q11EdgeS004G036082P07AtanRatio = q11EdgeS004G036082P07AtanUp := by
  have hBridge1 : q11EdgeS004G036082P07AtanRatio = N3.frac (4368722136918622) (68547845443459311) := rfl
  have hInt2 : 0 < (68547845443459311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70074569916 : Int)-1) * 68547845443459311 < (4368722136918622 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14135551939616106 rfl
  have hInt4 : (4368722136918622 : Int) * 1099511627776 ≤ (70074569916 : Int) * 68547845443459311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54412293503843204 rfl
  have hBridge5 : (rup q11EdgeS004G036082P07AtanRatio) = N3.frac (70074569916) 1099511627776 := root129_rup_cert (70074569916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P07AtanUp = N3.frac (17518642479) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70074569916 : Int) * 274877906944 = (17518642479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P07AtanRatio) = q11EdgeS004G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P07AtanH0 : Rat := ((255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS004G036082P07AtanH1 : Rat := ((70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS004G036082P07AtanH2 : Rat := ((174411967511327019023151833372612397851229603645329021592437334669391198699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G036082P07AtanH3 : Rat := ((144233081140660183099423170167064714553921630830799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G036082P07AtanH4 : Rat := ((13253990007621970913802911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P07AtanP1 : Rat := ((4910445348772223107225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082P07AtanP2 : Rat := ((24112473523278759833578541405932233847200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082P07AtanP3 : Rat := ((118402983459777565159031870127915862433806761523213082505462015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082P07AtanP4 : Rat := ((581411379410819209741954639027817103646476215554606983270356319754622728240149000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082P07AtanP5 : Rat := ((2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082P07AtanP6 : Rat := ((14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082P07AtanH6_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 6 0 = q11EdgeS004G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P07AtanH5_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 5 1 = q11EdgeS004G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4910445348772223107225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH6)) = q11EdgeS004G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 5 0 q11EdgeS004G036082P07AtanH6 q11EdgeS004G036082P07AtanH5 q11EdgeS004G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ff62f3191907817 : q11EdgeS004G036082P07AtanH4 = N3.frac (13253990007621970913802911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanH4_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 4 2 = q11EdgeS004G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH4 = N3.frac (13253990007621970913802911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ff62f3191907817
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4910445348772223107225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4910445348772223107225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH5) = N3.frac (-4910445348772223107225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4910445348772223107225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253990007621970913802911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH5)) = N3.frac (13253990007621970913802911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253990007621970913802911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253990007621970913802911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH5)) = q11EdgeS004G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 4 1 q11EdgeS004G036082P07AtanH5 q11EdgeS004G036082P07AtanH4 q11EdgeS004G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8051a111bdb2963d : q11EdgeS004G036082P07AtanH3 = N3.frac (144233081140660183099423170167064714553921630830799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanH3_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 3 3 = q11EdgeS004G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH3 = N3.frac (144233081140660183099423170167064714553921630830799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8051a111bdb2963d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH4 = N3.frac (13253990007621970913802911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ff62f3191907817
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4910445348772223107225 : Int) * (13253990007621970913802911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65082993585600828963089753121043484573670131975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH4) = N3.frac (-65082993585600828963089753121043484573670131975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65082993585600828963089753121043484573670131975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144233081140660183099423170167064714553921630830799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH4)) = N3.frac (144233081140660183099423170167064714553921630830799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144233081140660183099423170167064714553921630830799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144233081140660183099423170167064714553921630830799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH4)) = q11EdgeS004G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 3 2 q11EdgeS004G036082P07AtanH4 q11EdgeS004G036082P07AtanH3 q11EdgeS004G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e814d7965e9478a1 : q11EdgeS004G036082P07AtanH2 = N3.frac (174411967511327019023151833372612397851229603645329021592437334669391198699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanH2_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 2 4 = q11EdgeS004G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH2 = N3.frac (174411967511327019023151833372612397851229603645329021592437334669391198699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e814d7965e9478a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH3 = N3.frac (144233081140660183099423170167064714553921630830799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8051a111bdb2963d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4910445348772223107225 : Int) * (144233081140660183099423170167064714553921630830799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-101178380346605921118923840187307043138260429071451052320335851715631825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH3) = N3.frac (-101178380346605921118923840187307043138260429071451052320335851715631825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-101178380346605921118923840187307043138260429071451052320335851715631825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174411967511327019023151833372612397851229603645329021592437334669391198699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH3)) = N3.frac (174411967511327019023151833372612397851229603645329021592437334669391198699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174411967511327019023151833372612397851229603645329021592437334669391198699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174411967511327019023151833372612397851229603645329021592437334669391198699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH3)) = q11EdgeS004G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 2 3 q11EdgeS004G036082P07AtanH3 q11EdgeS004G036082P07AtanH2 q11EdgeS004G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c0b19244bb1ace8 : q11EdgeS004G036082P07AtanH1 = N3.frac (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanH1_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 1 5 = q11EdgeS004G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH1 = N3.frac (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c0b19244bb1ace8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH2 = N3.frac (174411967511327019023151833372612397851229603645329021592437334669391198699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e814d7965e9478a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4910445348772223107225 : Int) * (174411967511327019023151833372612397851229603645329021592437334669391198699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-171288086927241569871553225099074138523129960076864834764375325184082441156628538362081831500055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH2) = N3.frac (-171288086927241569871553225099074138523129960076864834764375325184082441156628538362081831500055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-171288086927241569871553225099074138523129960076864834764375325184082441156628538362081831500055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH2)) = N3.frac (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH2)) = q11EdgeS004G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 1 4 q11EdgeS004G036082P07AtanH2 q11EdgeS004G036082P07AtanH1 q11EdgeS004G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d3ded4d4745b9c3 : q11EdgeS004G036082P07AtanH0 = N3.frac (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanH0_exact : hsum (-q11EdgeS004G036082P07AtanDown ^ 2) 0 6 = q11EdgeS004G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge8 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (-4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P07AtanH0 = N3.frac (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d3ded4d4745b9c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P07AtanH1 = N3.frac (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c0b19244bb1ace8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4910445348772223107225 : Int) * (70316284098462791149164163078496145643366119277692676573487997732949168509604509612395667037406953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-345284270194242846144539533104368535684490542636865455190862529933800658494037320215476503007948476717457551552479535425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH1) = N3.frac (-345284270194242846144539533104368535684490542636865455190862529933800658494037320215476503007948476717457551552479535425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-345284270194242846144539533104368535684490542636865455190862529933800658494037320215476503007948476717457551552479535425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH1)) = N3.frac (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P07AtanDown ^ 2)) * q11EdgeS004G036082P07AtanH1)) = q11EdgeS004G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P07AtanDown ^ 2) 0 5 q11EdgeS004G036082P07AtanH1 q11EdgeS004G036082P07AtanH0 q11EdgeS004G036082P07AtanH1_exact hBridge33
theorem q11EdgeS004G036082P07AtanP0_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2c98de072eddeb9 : q11EdgeS004G036082P07AtanP1 = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP1_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP1 = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2c98de072eddeb9
  have hBridge2 : q11EdgeS004G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP0 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4910445348772223107225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4910445348772223107225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP0 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 0 q11EdgeS004G036082P07AtanP0 q11EdgeS004G036082P07AtanP1 q11EdgeS004G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29d7faf0bf6577d8 : q11EdgeS004G036082P07AtanP2 = N3.frac (24112473523278759833578541405932233847200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP2_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP2 = N3.frac (24112473523278759833578541405932233847200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29d7faf0bf6577d8
  have hBridge2 : q11EdgeS004G036082P07AtanP1 = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2c98de072eddeb9
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4910445348772223107225 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24112473523278759833578541405932233847200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP1 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (24112473523278759833578541405932233847200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24112473523278759833578541405932233847200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24112473523278759833578541405932233847200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP1 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 1 q11EdgeS004G036082P07AtanP1 q11EdgeS004G036082P07AtanP2 q11EdgeS004G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c1e2beec76ffcb5 : q11EdgeS004G036082P07AtanP3 = N3.frac (118402983459777565159031870127915862433806761523213082505462015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP3_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP3 = N3.frac (118402983459777565159031870127915862433806761523213082505462015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c1e2beec76ffcb5
  have hBridge2 : q11EdgeS004G036082P07AtanP2 = N3.frac (24112473523278759833578541405932233847200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29d7faf0bf6577d8
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24112473523278759833578541405932233847200625 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (118402983459777565159031870127915862433806761523213082505462015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP2 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (118402983459777565159031870127915862433806761523213082505462015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118402983459777565159031870127915862433806761523213082505462015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (118402983459777565159031870127915862433806761523213082505462015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP2 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 2 q11EdgeS004G036082P07AtanP2 q11EdgeS004G036082P07AtanP3 q11EdgeS004G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c189f7b21e87e0e9 : q11EdgeS004G036082P07AtanP4 = N3.frac (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP4_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP4 = N3.frac (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c189f7b21e87e0e9
  have hBridge2 : q11EdgeS004G036082P07AtanP3 = N3.frac (118402983459777565159031870127915862433806761523213082505462015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c1e2beec76ffcb5
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118402983459777565159031870127915862433806761523213082505462015625 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP3 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP3 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 3 q11EdgeS004G036082P07AtanP3 q11EdgeS004G036082P07AtanP4 q11EdgeS004G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d189143cfe5e134 : q11EdgeS004G036082P07AtanP5 = N3.frac (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP5_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP5 = N3.frac (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d189143cfe5e134
  have hBridge2 : q11EdgeS004G036082P07AtanP4 = N3.frac (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c189f7b21e87e0e9
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581411379410819209741954639027817103646476215554606983270356319754622728240149000390625 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP4 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP4 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 4 q11EdgeS004G036082P07AtanP4 q11EdgeS004G036082P07AtanP5 q11EdgeS004G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ceed39ee08fc3dd : q11EdgeS004G036082P07AtanP6 = N3.frac (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanP6_exact : (q11EdgeS004G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P07AtanP6 = N3.frac (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ceed39ee08fc3dd
  have hBridge2 : q11EdgeS004G036082P07AtanP5 = N3.frac (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d189143cfe5e134
  have hBridge3 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70074569915 : Int) * (70074569915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4910445348772223107225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P07AtanDown ^ 2) = (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanDown) := pow_two q11EdgeS004G036082P07AtanDown
  have hBridge10 : (q11EdgeS004G036082P07AtanDown ^ 2) = N3.frac (4910445348772223107225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2854988803751099471331013637570814940990737146249646842065872497926205826855738298554209331141126176259765625 : Int) * (4910445348772223107225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P07AtanP5 * (q11EdgeS004G036082P07AtanDown ^ 2)) = N3.frac (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P07AtanP5 * (q11EdgeS004G036082P07AtanDown ^ 2)) = q11EdgeS004G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P07AtanDown ^ 2) 5 q11EdgeS004G036082P07AtanP5 q11EdgeS004G036082P07AtanP6 q11EdgeS004G036082P07AtanP5_exact hBridge19
def q11EdgeS004G036082P07AtanSeries : QI := ⟨((281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855 : Rat) / (1287 * 2 ^ 520)), ((281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS004G036082P07AtanShifted : QI := ⟨((1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Rat) / (613689422607421875 * 2 ^ 520)), ((222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G036082P07AtanPositive : QI := ⟨((1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Rat) / (613689422607421875 * 2 ^ 520)), ((222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G036082P07AtanValue : QI := ⟨((72470732609 : Rat) / 137438953472), ((289882930437 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1837d4161803571d : q11EdgeS004G036082P07AtanSeries.lo = N3.frac (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd2e737d938b8ef8 : q11EdgeS004G036082P07AtanSeries.hi = N3.frac (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanSeries_exact : atser q11EdgeS004G036082P07AtanRatio = q11EdgeS004G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P07AtanRatio q11EdgeS004G036082P07AtanDown q11EdgeS004G036082P07AtanUp q11EdgeS004G036082P07AtanH0 q11EdgeS004G036082P07AtanP6 q11EdgeS004G036082P07AtanSeries
    q11EdgeS004G036082P07AtanDown_exact q11EdgeS004G036082P07AtanUp_exact q11EdgeS004G036082P07AtanH0_exact q11EdgeS004G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07AtanDown = N3.frac (70074569915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P07AtanUp = N3.frac (17518642479) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P07AtanH0 = N3.frac (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d3ded4d4745b9c3
  have hBridge7 : q11EdgeS004G036082P07AtanP6 = N3.frac (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ceed39ee08fc3dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70074569915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70074569915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (70074569915 : Int) * (255297453660409707529791458495193807022956382947456262315044413767590313921173240948119413471725696835436956473749522308799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (17889859265647852717841073503691279121705175066847037625000159528887196013946052071646134727093235218596921255994572763225787745182085 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) = N3.frac (17889859265647852717841073503691279121705175066847037625000159528887196013946052071646134727093235218596921255994572763225787745182085) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70074569915 : Int) * (14019266492176359674007895053995456405270644445599696041285385856941893948253500627610390916651100818492683563668661739687744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) = N3.frac (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat)) = N3.frac (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((17889859265647852717841073503691279121705175066847037625000159528887196013946052071646134727093235218596921255994572763225787745182085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) - ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat))) = N3.frac (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((17889859265647852717841073503691279121705175066847037625000159528887196013946052071646134727093235218596921255994572763225787745182085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (982394069963029116486452850223187309963472348700282314347801497700026935569405321872980717669348501967179279298270990972234357050858154296875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (281157666081678175788321152523681738370953086752044606917456468826112083988144363844665059682004625192702649514802871851297942962394136485521519543520698131105 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) + ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat))) = N3.frac (281157666081678175788321152523681738370953086752044606917456468826112083988144363844665059682004625192702649514802871851297942962394136485521519543520698131105) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17518642479 : Int) * 1099511627776 - (70074569915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G036082P07AtanUp - q11EdgeS004G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((281157666081678175788321152523681738370953086752044606917456468826112083988144363844665059682004625192702649514802871851297942962394136485521519543520698131105 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) + ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P07AtanUp - q11EdgeS004G036082P07AtanDown)) = N3.frac (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P07AtanSeries.lo = N3.frac (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1837d4161803571d
  have hBridge52 : q11EdgeS004G036082P07AtanSeries.hi = N3.frac (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2e737d938b8ef8
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) - ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat))) = q11EdgeS004G036082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanH0) + ((q11EdgeS004G036082P07AtanDown * q11EdgeS004G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P07AtanUp - q11EdgeS004G036082P07AtanDown)) = q11EdgeS004G036082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e44678031ed9b7cb : q11EdgeS004G036082P07AtanShifted.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_affd0af6f2d21897 : q11EdgeS004G036082P07AtanShifted.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanShifted_exact : atanS q11EdgeS004G036082P07AtanReduced = q11EdgeS004G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P07AtanReduced q11EdgeS004G036082P07AtanRatio q11EdgeS004G036082P07AtanIndex q11EdgeS004G036082P07AtanSeries q11EdgeS004G036082P07AtanShifted
    q11EdgeS004G036082P07AtanIndex_exact q11EdgeS004G036082P07AtanRatio_exact q11EdgeS004G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P07AtanSeries.lo = N3.frac (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1837d4161803571d
  have hBridge9 : q11EdgeS004G036082P07AtanSeries.hi = N3.frac (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2e737d938b8ef8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (281157666081677981274295299843916674053288742560957234149931426170213843123447819239331816939750894342520550983799482349800641904737923983118823473606147349855 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G036082P07AtanSeries.lo) = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (281157666085695866172577834525469854005696891787543052727066286697267818995182217272526098035099459147345363681685569111651193286060578030220763566709893587617 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G036082P07AtanSeries.hi) = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P07AtanShifted.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44678031ed9b7cb
  have hBridge21 : q11EdgeS004G036082P07AtanShifted.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_affd0af6f2d21897
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G036082P07AtanSeries.lo) = q11EdgeS004G036082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G036082P07AtanSeries.hi) = q11EdgeS004G036082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7fc6f84bdfedfe0d : q11EdgeS004G036082P07AtanPositive.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04fddf8227f4fb19 : q11EdgeS004G036082P07AtanPositive.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P07AtanPositive_exact : atanP q11EdgeS004G036082P07AtanMagnitude = q11EdgeS004G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P07AtanMagnitude q11EdgeS004G036082P07AtanReduced q11EdgeS004G036082P07AtanShifted q11EdgeS004G036082P07AtanPositive
    q11EdgeS004G036082P07AtanReduced_exact q11EdgeS004G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07AtanMagnitude = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hInt5 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (15457057943459311 : Int) * 1 ≤ (1 : Int) * 26545393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11088335806540689 rfl
  have hBridge8 : q11EdgeS004G036082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P07AtanShifted.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e44678031ed9b7cb
  have hBridge10 : q11EdgeS004G036082P07AtanShifted.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_affd0af6f2d21897
  have hBridge11 : q11EdgeS004G036082P07AtanPositive.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc6f84bdfedfe0d
  have hBridge12 : q11EdgeS004G036082P07AtanPositive.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fddf8227f4fb19
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082P07AtanShifted.lo = q11EdgeS004G036082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt19 : (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082P07AtanShifted.hi = q11EdgeS004G036082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082P07AtanValue_exact : atanI q11EdgeS004G036082P07AtanArgument = q11EdgeS004G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P07AtanArgument q11EdgeS004G036082P07AtanMagnitude q11EdgeS004G036082P07AtanPositive q11EdgeS004G036082P07AtanValue
    q11EdgeS004G036082P07AtanMagnitude_exact q11EdgeS004G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07AtanArgument = N3.frac (15457057943459311) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (0 : Int) * 26545393750000000 ≤ (15457057943459311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15457057943459311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P07AtanPositive.lo = N3.frac (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc6f84bdfedfe0d
  have hBridge10 : q11EdgeS004G036082P07AtanPositive.hi = N3.frac (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fddf8227f4fb19
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (579765860872 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1526558035213377935676781144250723066126505841269233979274123044752641038861007133815513655204403079458050757327038315741361067838256177636494347594349912617770310978381021184 rfl
  have hInt13 : (1110706197904893586619571817852615261868034529882129677505611301663062924788179349902894799617876629520527740730711253471003090995736964779846118812107953085877164580431572459 : Int) * 1099511627776 < ((579765860872 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 579868820967789357676706425657836988324903315359478212758374950617221059125400942251870649207316245668544823909046589953070236749021072793322559909413543382229689021618978815 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P07AtanPositive.lo) = N3.frac (579765860872) 1099511627776 := root129_rdn_cert (579765860872 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((579765860874 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305332003779801001375256936620238395428013159151104723950305326788586397136507258239183930164983459857407769109766915490391593021477702021044562614850299246575939466200875007 rfl
  have hInt17 : (222141239581361892687712508099469664474589476852623244529027509178923791098409617927239972395142952520999858127169065418930007538375362314341800294058931534577260860575348433 : Int) * 1099511627776 ≤ (579765860874 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115953367456432457295440577361473615462268672174637714456194272285386022460774356974292930717360405167911347137450065648494667895977748064918818885902391953424060533799124992 rfl
  have hBridge18 : (rup q11EdgeS004G036082P07AtanPositive.hi) = N3.frac (579765860874) 1099511627776 := root129_rup_cert (579765860874 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P07AtanValue.lo = N3.frac (72470732609) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G036082P07AtanValue.hi = N3.frac (289882930437) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (579765860872 : Int) * 137438953472 = (72470732609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P07AtanPositive.lo) = q11EdgeS004G036082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (579765860874 : Int) * 549755813888 = (289882930437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P07AtanPositive.hi) = q11EdgeS004G036082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P07 : EV := ⟨⟨((11021921571 : Rat) / 274877906944), ((22043843309 : Rat) / 549755813888)⟩, ⟨((178339427523 : Rat) / 1099511627776), ((356678856167 : Rat) / 2199023255552)⟩, ⟨((72470732609 : Rat) / 137438953472), ((289882930437 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G036082P07AtU_exact : edge q11EdgeS004G036082P07U q11EdgeS004G036082Y = q11EdgeS004G036082P07 := by
  refine q11Edge082_exact q11EdgeS004G036082P07U q11EdgeS004G036082Y q11EdgeS004G036082P07LogArgument q11EdgeS004G036082P07AtanArgument q11EdgeS004G036082P07LogValue q11EdgeS004G036082P07AtanValue q11EdgeS004G036082P07
    q11EdgeS004G036082P07LogArgument_exact q11EdgeS004G036082P07AtanArgument_exact q11EdgeS004G036082P07LogValue_exact q11EdgeS004G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P07U = N3.frac (15457057943459311) (26118426288445000) := rfl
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
  have hInt18 : (0 : Int) * 26118426288445000 ≤ (15457057943459311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15457057943459311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P07LogValue.lo = N3.frac (178339427523) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082P07LogValue.hi = N3.frac (356678856167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (178339427523 : Int) * (1099511627776 : Int) = (178339427523 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) = N3.frac (178339427523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (356678856167 : Int) * (2199023255552 : Int) = (356678856167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) = N3.frac (356678856167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P07AtanValue.lo = N3.frac (72470732609) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G036082P07AtanValue.hi = N3.frac (289882930437) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((178339427523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-921172200253 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-921172200253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15457057943459311 : Int) * (-921172200253 : Int) * (28717513403355632049848320000 : Int) = (-14238612075214524784049405683 : Int) * 26118426288445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (-14238612075214524784049405683) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (44871114692743175077888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (72470732609 : Int) * (44871114692743175077888 : Int) = (24047051655710872421875 : Int) * 5223685257689 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.lo) = N3.frac (24047051655710872421875) (44871114692743175077888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (44871114692743175077888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14238612075214524784049405683 : Int) * 44871114692743175077888 + (24047051655710872421875 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (1151500984440433565950594317 : Int) * 28717513403355632049848320000 * 44871114692743175077888 := rfl
  have hBridge57 : ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.lo)) = N3.frac (1151500984440433565950594317) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((356678856167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1842344399385 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1842344399385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11487005361342252819939328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15457057943459311 : Int) * (-1842344399385 : Int) * (11487005361342252819939328000 : Int) = (-5695444826620337522696184747 : Int) * 26118426288445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5695444826620337522696184747) (11487005361342252819939328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (289882930437 : Int) * (179484458770972700311552 : Int) = (96188206623175307109375 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.hi) = N3.frac (96188206623175307109375) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11487005361342252819939328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11487005361342252819939328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5695444826620337522696184747 : Int) * 179484458770972700311552 + (96188206623175307109375 : Int) * 11487005361342252819939328000) * (11487005361342252819939328000 : Int) = (460600397262882132303815253 : Int) * 11487005361342252819939328000 * 179484458770972700311552 := rfl
  have hBridge77 : ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.hi)) = N3.frac (460600397262882132303815253) (11487005361342252819939328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (44087686284 : Int) * 28717513403355632049848320000 ≤ (1151500984440433565950594317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4059299911277624334842068992 rfl
  have hInt80 : (1151500984440433565950594317 : Int) * 1099511627776 < ((44087686284 : Int)+1) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24658213492078007715006251007 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.lo))) = N3.frac (44087686284) 1099511627776 := root129_rdn_cert (44087686284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11487005361342252819939328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((44087686618 : Int)-1) * 11487005361342252819939328000 < (460600397262882132303815253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10127699468324079983633891327 rfl
  have hInt84 : (460600397262882132303815253 : Int) * 1099511627776 ≤ (44087686618 : Int) * 11487005361342252819939328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1359305893018172836305436672 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.hi))) = N3.frac (44087686618) 1099511627776 := root129_rup_cert (44087686618 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P07.g.lo = N3.frac (11021921571) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44087686284 : Int) * 274877906944 = (11021921571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.lo))) = q11EdgeS004G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P07.g.hi = N3.frac (22043843309) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44087686618 : Int) * 549755813888 = (22043843309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P07AtanValue.hi))) = q11EdgeS004G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P07.l.lo = N3.frac (178339427523) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (178339427523 : Int) * 1099511627776 = (178339427523 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.lo) = q11EdgeS004G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P07.l.hi = N3.frac (356678856167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (356678856167 : Int) * 2199023255552 = (356678856167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P07LogValue.hi) = q11EdgeS004G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P07.a.lo = N3.frac (72470732609) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (72470732609 : Int) * 137438953472 = (72470732609 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G036082P07AtanValue.lo = q11EdgeS004G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P07.a.hi = N3.frac (289882930437) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (289882930437 : Int) * 549755813888 = (289882930437 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G036082P07AtanValue.hi = q11EdgeS004G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P07_exact : edge (q11EdgeS004G036082X - pinnedEdge 7) q11EdgeS004G036082Y = q11EdgeS004G036082P07 := by
  rw [q11EdgeS004G036082P07U_exact]
  exact q11EdgeS004G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
