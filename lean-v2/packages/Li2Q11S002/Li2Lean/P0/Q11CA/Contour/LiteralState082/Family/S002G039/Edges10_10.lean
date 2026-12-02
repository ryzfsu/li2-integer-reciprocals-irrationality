/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G039.Coordinates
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
def q11EdgeS002G039082F01U : Rat := ((4897253848192609305781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082F01LogArgument : Rat := ((24052317180317997625160945135249438760019961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082F01AtanArgument : Rat := ((4897253848192609305781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082F01U_exact : q11EdgeS002G039082X + frequencyEdge 1 = q11EdgeS002G039082F01U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 2 + (3 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (4897253848192609305781 : Int) * 1260559970508674845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G039082X + frequencyEdge 1) = N3.frac (4897253848192609305781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082F01U = N3.frac (4897253848192609305781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4897253848192609305781 : Int) * 1260559970508674845000 = (4897253848192609305781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X + frequencyEdge 1) = q11EdgeS002G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082F01LogArgument_exact : q11EdgeS002G039082F01U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082F01LogArgument := by
  have hBridge1 : q11EdgeS002G039082F01U = N3.frac (4897253848192609305781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4897253848192609305781 : Int) * (4897253848192609305781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (23983095253637320431830320135249438760019961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082F01U * q11EdgeS002G039082F01U) = N3.frac (23983095253637320431830320135249438760019961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01U ^ 2) = (q11EdgeS002G039082F01U * q11EdgeS002G039082F01U) := pow_two q11EdgeS002G039082F01U
  have hBridge8 : (q11EdgeS002G039082F01U ^ 2) = N3.frac (23983095253637320431830320135249438760019961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23983095253637320431830320135249438760019961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082F01U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082F01LogArgument = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 = (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082F01U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082F01AtanArgument_exact : q11EdgeS002G039082F01U / q11EdgeS002G039082Y = q11EdgeS002G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G039082F01U = N3.frac (4897253848192609305781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4897253848192609305781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (4897253848192609305781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082F01U / q11EdgeS002G039082Y) = N3.frac (4897253848192609305781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082F01AtanArgument = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4897253848192609305781 : Int) * 263100601825000000000 = (4897253848192609305781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082F01U / q11EdgeS002G039082Y) = q11EdgeS002G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082F01LogK : Int := 4
def q11EdgeS002G039082F01LogDown : Rat := ((520091488989 : Rat) / 549755813888)
def q11EdgeS002G039082F01LogUp : Rat := ((1040182977979 : Rat) / 1099511627776)
def q11EdgeS002G039082F01LogY : Rat := ((-29664324899 : Rat) / 1069847302877)
theorem q11EdgeS002G039082F01LogK_exact : logRed q11EdgeS002G039082F01LogArgument = q11EdgeS002G039082F01LogK := by
  have hBridge1 : q11EdgeS002G039082F01LogArgument = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-570352903599232991998120912053634711594359 : Int) * 24052317180317997625160945135249438760019961 + (8633234854853595708925317344065557800027479 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082F01LogArgument.num = (24052317180317997625160945135249438760019961 : Int) ∧ q11EdgeS002G039082F01LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-570352903599232991998120912053634711594359) (8633234854853595708925317344065557800027479) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24052317180317997625160945135249438760019961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24052317180317997625160945135249438760019961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24052317180317997625160945135249438760019961 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25424183027981299119434550366972384400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24052317180317997625160945135249438760019961 : Int) * 1 * (25424183027981299119434550366972384400000000 : Int) = (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082F01LogArgument / pow2z (4 : Int)) = N3.frac (24052317180317997625160945135249438760019961) (25424183027981299119434550366972384400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25424183027981299119434550366972384400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25424183027981299119434550366972384399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24052317180317997625160945135249438760019961 : Int) * 3 ≤ (4 : Int) * 25424183027981299119434550366972384400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29539780570971203602255366062141221319940117 rfl
  have hBridge42 : (q11EdgeS002G039082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25424183027981299119434550366972384400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25424183027981299119434550366972384399999999 rfl
  have hInt45 : (2 : Int) * 25424183027981299119434550366972384400000000 ≤ (24052317180317997625160945135249438760019961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21308585484991394636613734671803547480059883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24052317180317997625160945135249438760019961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G039082F01LogDown_exact : rdn (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK) = q11EdgeS002G039082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogArgument = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25424183027981299119434550366972384400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24052317180317997625160945135249438760019961 : Int) * 1 * (25424183027981299119434550366972384400000000 : Int) = (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK) = N3.frac (24052317180317997625160945135249438760019961) (25424183027981299119434550366972384400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25424183027981299119434550366972384400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040182977978 : Int) * 25424183027981299119434550366972384400000000 ≤ (24052317180317997625160945135249438760019961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12779058402993383459971345940623606162036736 rfl
  have hInt18 : (24052317180317997625160945135249438760019961 : Int) * 1099511627776 < ((1040182977978 : Int)+1) * 25424183027981299119434550366972384400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12645124624987915659463204426348778237963263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK)) = N3.frac (1040182977978) 1099511627776 := root129_rdn_cert (1040182977978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F01LogDown = N3.frac (520091488989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040182977978 : Int) * 549755813888 = (520091488989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK)) = q11EdgeS002G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F01LogUp_exact : rup (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK) = q11EdgeS002G039082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogArgument = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25424183027981299119434550366972384400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24052317180317997625160945135249438760019961 : Int) * 1 * (25424183027981299119434550366972384400000000 : Int) = (24052317180317997625160945135249438760019961 : Int) * 1589011439248831194964659397935774025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK) = N3.frac (24052317180317997625160945135249438760019961) (25424183027981299119434550366972384400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25424183027981299119434550366972384400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040182977979 : Int)-1) * 25424183027981299119434550366972384400000000 < (24052317180317997625160945135249438760019961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12779058402993383459971345940623606162036735 rfl
  have hInt18 : (24052317180317997625160945135249438760019961 : Int) * 1099511627776 ≤ (1040182977979 : Int) * 25424183027981299119434550366972384400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12645124624987915659463204426348778237963264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK)) = N3.frac (1040182977979) 1099511627776 := root129_rup_cert (1040182977979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F01LogUp = N3.frac (1040182977979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040182977979 : Int) * 1099511627776 = (1040182977979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082F01LogArgument / pow2z q11EdgeS002G039082F01LogK)) = q11EdgeS002G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F01LogY_exact : logCoordinate q11EdgeS002G039082F01LogDown = q11EdgeS002G039082F01LogY := by
  have hBridge1 : q11EdgeS002G039082F01LogDown = N3.frac (520091488989) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((520091488989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-29664324899 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082F01LogDown - (1 : Rat)) = N3.frac (-29664324899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((520091488989 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069847302877 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082F01LogDown + (1 : Rat)) = N3.frac (1069847302877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29664324899 : Int) * 549755813888 * (1069847302877 : Int) = (-29664324899 : Int) * 549755813888 * (1069847302877 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082F01LogDown - (1 : Rat)) / (q11EdgeS002G039082F01LogDown + (1 : Rat))) = N3.frac (-29664324899) (1069847302877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082F01LogDown = ((q11EdgeS002G039082F01LogDown - (1 : Rat)) / (q11EdgeS002G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082F01LogDown = N3.frac (-29664324899) (1069847302877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt23 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29664324899 : Int) * 1069847302877 = (-29664324899 : Int) * 1069847302877 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082F01LogDown = q11EdgeS002G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082F01LogH0 : Rat := ((618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172 : Rat) / 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435)
def q11EdgeS002G039082F01LogH1 : Rat := ((180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337 : Rat) / 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515)
def q11EdgeS002G039082F01LogH2 : Rat := ((94516993738414350282058930737523511882778154821866590597705907081070470432 : Rat) / 472325432204695632847498357530650506891341635510323109268548438231741572035)
def q11EdgeS002G039082F01LogH3 : Rat := ((11797486135079203466708098577541161257891597590205 : Rat) / 82533019463238542707310067021391463298846569206383)
def q11EdgeS002G039082F01LogH4 : Rat := ((1145293228704593270862748 : Rat) / 10301159263258722352294161)
def q11EdgeS002G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F01LogP1 : Rat := ((879972171713431360201 : Rat) / 1144573251473191372477129)
def q11EdgeS002G039082F01LogP2 : Rat := ((774351022990052727300098238460249006760401 : Rat) / 1310047927987913376306509000339547036489628082641)
def q11EdgeS002G039082F01LogP3 : Rat := ((681407351369073913451567554741559828265163245562803129934200601 : Rat) / 1499445816522843278880947166763969863147116303207374950058883930894417689)
def q11EdgeS002G039082F01LogP4 : Rat := ((599619506805741167417641146138549737319793420170941367478976004770811645401021680801 : Rat) / 1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881)
def q11EdgeS002G039082F01LogP5 : Rat := ((527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001 : Rat) / 1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649)
def q11EdgeS002G039082F01LogP6 : Rat := ((464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201 : Rat) / 2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721)
theorem q11EdgeS002G039082F01LogH6_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 6 0 = q11EdgeS002G039082F01LogH6 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082F01LogH5_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 5 1 = q11EdgeS002G039082F01LogH5 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1144573251473191372477129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH6)) = q11EdgeS002G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 5 0 q11EdgeS002G039082F01LogH6 q11EdgeS002G039082F01LogH5 q11EdgeS002G039082F01LogH6_exact hBridge32
theorem q11EdgeS002G039082F01LogH4_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 4 2 = q11EdgeS002G039082F01LogH4 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH4 = N3.frac (1145293228704593270862748) (10301159263258722352294161) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (1 : Int) * (1144573251473191372477129 : Int) = (79997470155766487291 : Int) * 1144573251473191372477129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH5) = N3.frac (79997470155766487291) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10301159263258722352294161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1144573251473191372477129 + (79997470155766487291 : Int) * 9) * (10301159263258722352294161 : Int) = (1145293228704593270862748 : Int) * 9 * 1144573251473191372477129 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH5)) = N3.frac (1145293228704593270862748) (10301159263258722352294161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10301159263258722352294161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10301159263258722352294161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1145293228704593270862748 : Int) * 10301159263258722352294161 = (1145293228704593270862748 : Int) * 10301159263258722352294161 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH5)) = q11EdgeS002G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 4 1 q11EdgeS002G039082F01LogH5 q11EdgeS002G039082F01LogH4 q11EdgeS002G039082F01LogH5_exact hBridge32
theorem q11EdgeS002G039082F01LogH3_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 3 3 = q11EdgeS002G039082F01LogH3 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH3 = N3.frac (11797486135079203466708098577541161257891597590205) (82533019463238542707310067021391463298846569206383) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH4 = N3.frac (1145293228704593270862748) (10301159263258722352294161) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10301159263258722352294161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11790431351891220386758581003055923328406652743769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (1145293228704593270862748 : Int) * (11790431351891220386758581003055923328406652743769 : Int) = (1007826169711868564216796355033989926420692348 : Int) * 1144573251473191372477129 * 10301159263258722352294161 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH4) = N3.frac (1007826169711868564216796355033989926420692348) (11790431351891220386758581003055923328406652743769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11790431351891220386758581003055923328406652743769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82533019463238542707310067021391463298846569206383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11790431351891220386758581003055923328406652743769 + (1007826169711868564216796355033989926420692348 : Int) * 7) * (82533019463238542707310067021391463298846569206383 : Int) = (11797486135079203466708098577541161257891597590205 : Int) * 7 * 11790431351891220386758581003055923328406652743769 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH4)) = N3.frac (11797486135079203466708098577541161257891597590205) (82533019463238542707310067021391463298846569206383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82533019463238542707310067021391463298846569206383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82533019463238542707310067021391463298846569206383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11797486135079203466708098577541161257891597590205 : Int) * 82533019463238542707310067021391463298846569206383 = (11797486135079203466708098577541161257891597590205 : Int) * 82533019463238542707310067021391463298846569206383 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH4)) = q11EdgeS002G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 3 2 q11EdgeS002G039082F01LogH4 q11EdgeS002G039082F01LogH3 q11EdgeS002G039082F01LogH4_exact hBridge32
theorem q11EdgeS002G039082F01LogH2_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 2 4 = q11EdgeS002G039082F01LogH2 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH2 = N3.frac (94516993738414350282058930737523511882778154821866590597705907081070470432) (472325432204695632847498357530650506891341635510323109268548438231741572035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH3 = N3.frac (11797486135079203466708098577541161257891597590205) (82533019463238542707310067021391463298846569206383) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82533019463238542707310067021391463298846569206383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94465086440939126569499671506130101378268327102064621853709687646348314407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (11797486135079203466708098577541161257891597590205 : Int) * (94465086440939126569499671506130101378268327102064621853709687646348314407 : Int) = (10381459495044742511851846278682100901965543960393748799243886944431205 : Int) * 1144573251473191372477129 * 82533019463238542707310067021391463298846569206383 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH3) = N3.frac (10381459495044742511851846278682100901965543960393748799243886944431205) (94465086440939126569499671506130101378268327102064621853709687646348314407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94465086440939126569499671506130101378268327102064621853709687646348314407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472325432204695632847498357530650506891341635510323109268548438231741572035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94465086440939126569499671506130101378268327102064621853709687646348314407 + (10381459495044742511851846278682100901965543960393748799243886944431205 : Int) * 5) * (472325432204695632847498357530650506891341635510323109268548438231741572035 : Int) = (94516993738414350282058930737523511882778154821866590597705907081070470432 : Int) * 5 * 94465086440939126569499671506130101378268327102064621853709687646348314407 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH3)) = N3.frac (94516993738414350282058930737523511882778154821866590597705907081070470432) (472325432204695632847498357530650506891341635510323109268548438231741572035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472325432204695632847498357530650506891341635510323109268548438231741572035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472325432204695632847498357530650506891341635510323109268548438231741572035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94516993738414350282058930737523511882778154821866590597705907081070470432 : Int) * 472325432204695632847498357530650506891341635510323109268548438231741572035 = (94516993738414350282058930737523511882778154821866590597705907081070470432 : Int) * 472325432204695632847498357530650506891341635510323109268548438231741572035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH3)) = q11EdgeS002G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 2 3 q11EdgeS002G039082F01LogH3 q11EdgeS002G039082F01LogH2 q11EdgeS002G039082F01LogH3_exact hBridge32
theorem q11EdgeS002G039082F01LogH1_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 1 5 = q11EdgeS002G039082F01LogH1 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH1 = N3.frac (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337) (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH2 = N3.frac (94516993738414350282058930737523511882778154821866590597705907081070470432) (472325432204695632847498357530650506891341635510323109268548438231741572035) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472325432204695632847498357530650506891341635510323109268548438231741572035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (94516993738414350282058930737523511882778154821866590597705907081070470432 : Int) * (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) = (83172324243817269320164209537704166877943637602720867461924703261533577749058971171436712076832 : Int) * 1144573251473191372477129 * 472325432204695632847498357530650506891341635510323109268548438231741572035 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH2) = N3.frac (83172324243817269320164209537704166877943637602720867461924703261533577749058971171436712076832) (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 + (83172324243817269320164209537704166877943637602720867461924703261533577749058971171436712076832 : Int) * 3) * (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) = (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337 : Int) * 3 * 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH2)) = N3.frac (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337) (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337 : Int) * 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 = (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337 : Int) * 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH2)) = q11EdgeS002G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 1 4 q11EdgeS002G039082F01LogH2 q11EdgeS002G039082F01LogH1 q11EdgeS002G039082F01LogH2_exact hBridge32
theorem q11EdgeS002G039082F01LogH0_exact : hsum (q11EdgeS002G039082F01LogY ^ 2) 0 6 = q11EdgeS002G039082F01LogH0 := by
  have hBridge1 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt2 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge6 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge8 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F01LogH0 = N3.frac (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172) (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F01LogH1 = N3.frac (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337) (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515) := rfl
  have hInt19 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (879972171713431360201 : Int) * (180286857554913449760839049138846777496874573219722292322909715851719016655575369634755138893239337 : Int) * (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) = (158647417573987238114910804365991360200441598088978310390925338746445515662602126548268266514087067906669044918949426737 : Int) * 1144573251473191372477129 * 540611055692008897474556654787927219989989888746358714366343373445372449233478931990751106543487515 := rfl
  have hBridge23 : ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH1) = N3.frac (158647417573987238114910804365991360200441598088978310390925338746445515662602126548268266514087067906669044918949426737) (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 + (158647417573987238114910804365991360200441598088978310390925338746445515662602126548268266514087067906669044918949426737 : Int) * 1) * (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) = (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172 : Int) * 1 * 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH1)) = N3.frac (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172) (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172 : Int) * 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 = (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172 : Int) * 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F01LogY ^ 2) * q11EdgeS002G039082F01LogH1)) = q11EdgeS002G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 0 5 q11EdgeS002G039082F01LogH1 q11EdgeS002G039082F01LogH0 q11EdgeS002G039082F01LogH1_exact hBridge32
theorem q11EdgeS002G039082F01LogP0_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F01LogP0 := by
  have hBridge1 : q11EdgeS002G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082F01LogP1_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F01LogP1 := by
  have hBridge1 : q11EdgeS002G039082F01LogP1 = N3.frac (879972171713431360201) (1144573251473191372477129) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (879972171713431360201 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP0 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (879972171713431360201 : Int) * 1144573251473191372477129 = (879972171713431360201 : Int) * 1144573251473191372477129 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP0 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 0 q11EdgeS002G039082F01LogP0 q11EdgeS002G039082F01LogP1 q11EdgeS002G039082F01LogP0_exact hBridge19
theorem q11EdgeS002G039082F01LogP2_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F01LogP2 := by
  have hBridge1 : q11EdgeS002G039082F01LogP2 = N3.frac (774351022990052727300098238460249006760401) (1310047927987913376306509000339547036489628082641) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP1 = N3.frac (879972171713431360201) (1144573251473191372477129) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310047927987913376306509000339547036489628082641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879972171713431360201 : Int) * (879972171713431360201 : Int) * (1310047927987913376306509000339547036489628082641 : Int) = (774351022990052727300098238460249006760401 : Int) * 1144573251473191372477129 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP1 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (774351022990052727300098238460249006760401) (1310047927987913376306509000339547036489628082641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310047927987913376306509000339547036489628082641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310047927987913376306509000339547036489628082641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (774351022990052727300098238460249006760401 : Int) * 1310047927987913376306509000339547036489628082641 = (774351022990052727300098238460249006760401 : Int) * 1310047927987913376306509000339547036489628082641 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP1 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 1 q11EdgeS002G039082F01LogP1 q11EdgeS002G039082F01LogP2 q11EdgeS002G039082F01LogP1_exact hBridge19
theorem q11EdgeS002G039082F01LogP3_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F01LogP3 := by
  have hBridge1 : q11EdgeS002G039082F01LogP3 = N3.frac (681407351369073913451567554741559828265163245562803129934200601) (1499445816522843278880947166763969863147116303207374950058883930894417689) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP2 = N3.frac (774351022990052727300098238460249006760401) (1310047927987913376306509000339547036489628082641) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1310047927987913376306509000339547036489628082641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1499445816522843278880947166763969863147116303207374950058883930894417689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (774351022990052727300098238460249006760401 : Int) * (879972171713431360201 : Int) * (1499445816522843278880947166763969863147116303207374950058883930894417689 : Int) = (681407351369073913451567554741559828265163245562803129934200601 : Int) * 1310047927987913376306509000339547036489628082641 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP2 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (681407351369073913451567554741559828265163245562803129934200601) (1499445816522843278880947166763969863147116303207374950058883930894417689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1499445816522843278880947166763969863147116303207374950058883930894417689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1499445816522843278880947166763969863147116303207374950058883930894417689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681407351369073913451567554741559828265163245562803129934200601 : Int) * 1499445816522843278880947166763969863147116303207374950058883930894417689 = (681407351369073913451567554741559828265163245562803129934200601 : Int) * 1499445816522843278880947166763969863147116303207374950058883930894417689 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP2 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 2 q11EdgeS002G039082F01LogP2 q11EdgeS002G039082F01LogP3 q11EdgeS002G039082F01LogP2_exact hBridge19
theorem q11EdgeS002G039082F01LogP4_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F01LogP4 := by
  have hBridge1 : q11EdgeS002G039082F01LogP4 = N3.frac (599619506805741167417641146138549737319793420170941367478976004770811645401021680801) (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP3 = N3.frac (681407351369073913451567554741559828265163245562803129934200601) (1499445816522843278880947166763969863147116303207374950058883930894417689) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1499445816522843278880947166763969863147116303207374950058883930894417689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681407351369073913451567554741559828265163245562803129934200601 : Int) * (879972171713431360201 : Int) * (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 : Int) = (599619506805741167417641146138549737319793420170941367478976004770811645401021680801 : Int) * 1499445816522843278880947166763969863147116303207374950058883930894417689 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP3 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (599619506805741167417641146138549737319793420170941367478976004770811645401021680801) (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (599619506805741167417641146138549737319793420170941367478976004770811645401021680801 : Int) * 1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 = (599619506805741167417641146138549737319793420170941367478976004770811645401021680801 : Int) * 1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP3 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 3 q11EdgeS002G039082F01LogP3 q11EdgeS002G039082F01LogP4 q11EdgeS002G039082F01LogP3_exact hBridge19
theorem q11EdgeS002G039082F01LogP5_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F01LogP5 := by
  have hBridge1 : q11EdgeS002G039082F01LogP5 = N3.frac (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001) (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP4 = N3.frac (599619506805741167417641146138549737319793420170941367478976004770811645401021680801) (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (599619506805741167417641146138549737319793420170941367478976004770811645401021680801 : Int) * (879972171713431360201 : Int) * (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 : Int) = (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001 : Int) * 1716225573625425071347798904088657841238063138877329251956645629985309362645964863462701925534881 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP4 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001) (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001 : Int) * 1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 = (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001 : Int) * 1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP4 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 4 q11EdgeS002G039082F01LogP4 q11EdgeS002G039082F01LogP5 q11EdgeS002G039082F01LogP4_exact hBridge19
theorem q11EdgeS002G039082F01LogP6_exact : (q11EdgeS002G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F01LogP6 := by
  have hBridge1 : q11EdgeS002G039082F01LogP6 = N3.frac (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201) (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721) := rfl
  have hBridge2 : q11EdgeS002G039082F01LogP5 = N3.frac (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001) (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649) := rfl
  have hBridge3 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hInt4 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge8 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge10 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge9.trans hBridge8
  have hInt11 : (1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (527648479605584690700048840813177264673308495116889938127067921510222318389900031513746772819948677201001 : Int) * (879972171713431360201 : Int) * (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 : Int) = (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201 : Int) * 1964345885065895764833620038659580589045404148651003734549481795585728678271805215749426195049033824378118681275264236649 * 1144573251473191372477129 := rfl
  have hBridge15 : (q11EdgeS002G039082F01LogP5 * (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201) (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201 : Int) * 2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 = (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201 : Int) * 2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 := rfl
  have hBridge19 : (q11EdgeS002G039082F01LogP5 * (q11EdgeS002G039082F01LogY ^ 2)) = q11EdgeS002G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01LogY ^ 2) 5 q11EdgeS002G039082F01LogP5 q11EdgeS002G039082F01LogP6 q11EdgeS002G039082F01LogP5_exact hBridge19
def q11EdgeS002G039082F01LogPositive : QI := ⟨((2987504213619 : Rat) / 1099511627776), ((2987504213621 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082F01LogPositive_exact : logPos q11EdgeS002G039082F01LogArgument q11EdgeS002G039082F01LogK = q11EdgeS002G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082F01LogArgument q11EdgeS002G039082F01LogK q11EdgeS002G039082F01LogDown q11EdgeS002G039082F01LogUp q11EdgeS002G039082F01LogY q11EdgeS002G039082F01LogH0 q11EdgeS002G039082F01LogP6 q11EdgeS002G039082F01LogPositive
    q11EdgeS002G039082F01LogDown_exact q11EdgeS002G039082F01LogUp_exact q11EdgeS002G039082F01LogY_exact q11EdgeS002G039082F01LogH0_exact q11EdgeS002G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01LogDown = N3.frac (520091488989) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082F01LogUp = N3.frac (1040182977979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F01LogY = N3.frac (-29664324899) (1069847302877) := rfl
  have hBridge7 : q11EdgeS002G039082F01LogH0 = N3.frac (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172) (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435) := rfl
  have hBridge8 : q11EdgeS002G039082F01LogP6 = N3.frac (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201) (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (520091488989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520091488988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069847302877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069847302876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29664324899 : Int) * 1 < (0 : Int) * 1069847302877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29664324898 rfl
  have hBridge16 : q11EdgeS002G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082F01LogY) = N3.frac (29664324899) (1069847302877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29664324899) (1069847302877))
  have hInt18 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29664324899 : Int) * (618927601213331153160705222982133876909502748423155154693477690948250979171281245087617519706959741747014053646627183971172 : Int) * (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) = (-18360069451350961937437490494508260996957963549757934443513926980497228441931768624384333826431789050696558750492564520846291257811628 : Int) * 1069847302877 * 618768953795757165922590312177767885549302306825066176383086765609504533655618642961069251440445654679107384601708234544435 := rfl
  have hBridge22 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0) = N3.frac (-18360069451350961937437490494508260996957963549757934443513926980497228441931768624384333826431789050696558750492564520846291257811628) (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18360069451350961937437490494508260996957963549757934443513926980497228441931768624384333826431789050696558750492564520846291257811628 : Int) * (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) = (-36720138902701923874874980989016521993915927099515868887027853960994456883863537248768667652863578101393117500985129041692582515623256 : Int) * 1 * 661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) = N3.frac (-36720138902701923874874980989016521993915927099515868887027853960994456883863537248768667652863578101393117500985129041692582515623256) (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2405378084949027613818586771821645375399874513561134328700996658927230931963398443987730311512032064919311241942440898267777711842347282511881513363485074317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29664324899 : Int) * (464315978499816556512687382138442722400891261061159603191862787802612729825165369938934239765879154747953174585691820908761201 : Int) * (2405378084949027613818586771821645375399874513561134328700996658927230931963398443987730311512032064919311241942440898267777711842347282511881513363485074317 : Int) = (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 1069847302877 * 2248337756687856190156879876913557635299513488330936595131746441509172776097587353966282378944207889010726245940501498388559657979658542396100721 := rfl
  have hBridge32 : ((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) = N3.frac (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699) (2405378084949027613818586771821645375399874513561134328700996658927230931963398443987730311512032064919311241942440898267777711842347282511881513363485074317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069847302877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29664324899 : Int) * (-29664324899 : Int) * (1144573251473191372477129 : Int) = (879972171713431360201 : Int) * 1069847302877 * 1069847302877 := rfl
  have hBridge37 : (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) = N3.frac (879972171713431360201) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082F01LogY ^ 2) = (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogY) := pow_two q11EdgeS002G039082F01LogY
  have hBridge39 : (q11EdgeS002G039082F01LogY ^ 2) = N3.frac (879972171713431360201) (1144573251473191372477129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1144573251473191372477129 - (879972171713431360201 : Int) * 1) * (1144573251473191372477129 : Int) = (1143693279301477941116928 : Int) * 1 * 1144573251473191372477129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2)) = N3.frac (1143693279301477941116928) (1144573251473191372477129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2405378084949027613818586771821645375399874513561134328700996658927230931963398443987730311512032064919311241942440898267777711842347282511881513363485074317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1144573251473191372477129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2403528779302158696264753299661817297873289771087104815943136720243377229487061756080791793441097040730542007695286847986748154050515898200586095066605420544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1143693279301477941116928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 1144573251473191372477129 * (2403528779302158696264753299661817297873289771087104815943136720243377229487061756080791793441097040730542007695286847986748154050515898200586095066605420544 : Int) = (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 2405378084949027613818586771821645375399874513561134328700996658927230931963398443987730311512032064919311241942440898267777711842347282511881513363485074317 * (1143693279301477941116928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))) = N3.frac (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699) (2403528779302158696264753299661817297873289771087104815943136720243377229487061756080791793441097040730542007695286847986748154050515898200586095066605420544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2403528779302158696264753299661817297873289771087104815943136720243377229487061756080791793441097040730542007695286847986748154050515898200586095066605420544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * (1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 : Int) = (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 1 * 2403528779302158696264753299661817297873289771087104815943136720243377229487061756080791793441097040730542007695286847986748154050515898200586095066605420544 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2)))) = N3.frac (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699) (1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G039082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G039082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1040182977979 : Int) * 549755813888 - (520091488989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040182977978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (520091488989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1040182977978 : Int) = (1 : Int) * 1099511627776 * (520091488989 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) / q11EdgeS002G039082F01LogDown) = N3.frac (1) (1040182977978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36720138902701923874874980989016521993915927099515868887027853960994456883863537248768667652863578101393117500985129041692582515623256 : Int) * 1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 - (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495) * (14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840 : Int) = (-777714371815498836271402242537259525094913990680845780209056295588771862962804228586099784032206962247202446541136441345418265259420640290824712431230400147 : Int) * 661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 * 1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) = N3.frac (-777714371815498836271402242537259525094913990680845780209056295588771862962804228586099784032206962247202446541136441345418265259420640290824712431230400147) (14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-777714371815498836271402242537259525094913990680845780209056295588771862962804228586099784032206962247202446541136441345418265259420640290824712431230400147 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840) * (1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000 : Int) = (3633079549735768219264473026353467209515990408606887374624443996307157834891266397663181918390316859800970595368337150241684330912905020726955354860264802819932526732291037 : Int) * 14020584545929259061544394248027267570927523664674778093001630868086367172007860243804618795073066070928161711555839946589364231961342739503418887888531619840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogK : Rat) * L2.lo)) = N3.frac (3633079549735768219264473026353467209515990408606887374624443996307157834891266397663181918390316859800970595368337150241684330912905020726955354860264802819932526732291037) (1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36720138902701923874874980989016521993915927099515868887027853960994456883863537248768667652863578101393117500985129041692582515623256 : Int) * 1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 + (13773620042015656944291752919372534315202103695288065978777335170404598298607013000272073078210604940814781426148431892124413702069443699 : Int) * 661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495) * (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) = (-2333143115446496507850053324670682589184319267686459938563021628096150970373999223829977471194129976722562224148666978179220095947871688423765178148830141511 : Int) * 661988296322413835488328620848834420517068296565911357860484531307201904327767278328778779565578130849337550337991075614245105559839495 * 1201764389651079348132376649830908648936644885543552407971568360121688614743530878040395896720548520365271003847643423993374077025257949100293047533302710272 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) = N3.frac (-2333143115446496507850053324670682589184319267686459938563021628096150970373999223829977471194129976722562224148666978179220095947871688423765178148830141511) (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040182977978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2333143115446496507850053324670682589184319267686459938563021628096150970373999223829977471194129976722562224148666978179220095947871688423765178148830141511 : Int) * 1040182977978 + (1 : Int) * 42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520) * (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) = (-2333143115406059628446824531850056162642146430767847746654768922098700537055907557222238003459075265343320252104852386435697601141072814253346285319899929671 : Int) * 42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 * 1040182977978 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) / q11EdgeS002G039082F01LogDown)) = N3.frac (-2333143115406059628446824531850056162642146430767847746654768922098700537055907557222238003459075265343320252104852386435697601141072814253346285319899929671) (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2333143115406059628446824531850056162642146430767847746654768922098700537055907557222238003459075265343320252104852386435697601141072814253346285319899929671 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520) * (4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000 : Int) = (10899238649211161019233660817409636545366697600661495483097988117675489655048071033938899712795542401485807304699699268341677360946251681937393032846072975167794046514494569 : Int) * 42061753637787777184633182744081802712782570994024334279004892604259101516023580731413856385219198212784485134667519839768092695884028218510256663665594859520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) / q11EdgeS002G039082F01LogDown)) + ((q11EdgeS002G039082F01LogK : Rat) * L2.hi)) = N3.frac (10899238649211161019233660817409636545366697600661495483097988117675489655048071033938899712795542401485807304699699268341677360946251681937393032846072975167794046514494569) (4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987504213619 : Int) * 1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000 ≤ (3633079549735768219264473026353467209515990408606887374624443996307157834891266397663181918390316859800970595368337150241684330912905020726955354860264802819932526732291037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1162060020579349563007894926753490374413244444945159974054301881973732205899196627618818630016279574951359210646737070541610877993212840445010245806791485909952273645043712 rfl
  have hInt115 : (3633079549735768219264473026353467209515990408606887374624443996307157834891266397663181918390316859800970595368337150241684330912905020726955354860264802819932526732291037 : Int) * 1099511627776 < ((2987504213619 : Int)+1) * 1337107138245511919168891358187414891331436506717183884906924330528866498184953712826215629107767684071365519671997065218864844509252809477178467549184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175047117666162356160996431433924516918192061772023910852622448555134292285757085207396999091488109120006309025259994677253966516039969032168221742392514090047726354956287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogK : Rat) * L2.lo))) = N3.frac (2987504213619) 1099511627776 := root129_rdn_cert (2987504213619 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987504213621 : Int)-1) * 4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000 < (10899238649211161019233660817409636545366697600661495483097988117675489655048071033938899712795542401485807304699699268341677360946251681937393032846072975167794046514494569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3714972891454306414820177261272022369633643528147733667625068849743420596087071867780489628667770130020859407135887822184410280079607770702227197966218814273782739101548543 rfl
  have hInt119 : (10899238649211161019233660817409636545366697600661495483097988117675489655048071033938899712795542401485807304699699268341677360946251681937393032846072975167794046514494569 : Int) * 1099511627776 ≤ (2987504213621 : Int) * 4011321414736535757506674074562244673994309520151551654720772991586599494554861138478646887323303052214096559015991195656594533527758428431535402647552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296348523282229342686496813290222304360665992003817987095704141843178898467789270698157258655532922193237151880103373472184253448150657729308204681333185726217260898451456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) / q11EdgeS002G039082F01LogDown)) + ((q11EdgeS002G039082F01LogK : Rat) * L2.hi))) = N3.frac (2987504213621) 1099511627776 := root129_rup_cert (2987504213621 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082F01LogPositive.lo = N3.frac (2987504213619) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082F01LogPositive.hi = N3.frac (2987504213621) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987504213619 : Int) * 1099511627776 = (2987504213619 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogK : Rat) * L2.lo))) = q11EdgeS002G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987504213621 : Int) * 1099511627776 = (2987504213621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082F01LogY * q11EdgeS002G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F01LogY) * q11EdgeS002G039082F01LogP6) / ((1 : Rat) - (q11EdgeS002G039082F01LogY ^ 2))))) + ((q11EdgeS002G039082F01LogUp - q11EdgeS002G039082F01LogDown) / q11EdgeS002G039082F01LogDown)) + ((q11EdgeS002G039082F01LogK : Rat) * L2.hi))) = q11EdgeS002G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082F01LogValue : QI := ⟨((2987504213619 : Rat) / 1099511627776), ((2987504213621 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082F01LogValue_exact : logI q11EdgeS002G039082F01LogArgument = q11EdgeS002G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082F01LogArgument q11EdgeS002G039082F01LogK q11EdgeS002G039082F01LogPositive q11EdgeS002G039082F01LogValue q11EdgeS002G039082F01LogK_exact q11EdgeS002G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01LogArgument = N3.frac (24052317180317997625160945135249438760019961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (24052317180317997625160945135249438760019961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24052317180317997625160945135249438760019960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F01LogPositive.lo = N3.frac (2987504213619) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082F01LogPositive.hi = N3.frac (2987504213621) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082F01LogValue.lo = N3.frac (2987504213619) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082F01LogValue.hi = N3.frac (2987504213621) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2987504213619 : Int) * 1099511627776 = (2987504213619 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082F01LogPositive.lo = q11EdgeS002G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2987504213621 : Int) * 1099511627776 = (2987504213621 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082F01LogPositive.hi = q11EdgeS002G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082F01AtanMagnitude : Rat := ((4897253848192609305781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082F01AtanReduced : Rat := ((263100601825000000000 : Rat) / 4897253848192609305781)
def q11EdgeS002G039082F01AtanRatio : Rat := ((263100601825000000000 : Rat) / 4897253848192609305781)
def q11EdgeS002G039082F01AtanDown : Rat := ((29535141525 : Rat) / 549755813888)
def q11EdgeS002G039082F01AtanUp : Rat := ((59070283051 : Rat) / 1099511627776)
def q11EdgeS002G039082F01AtanIndex : Nat := 0
theorem q11EdgeS002G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082F01AtanArgument = q11EdgeS002G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082F01AtanArgument = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (4897253848192609305781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897253848192609305781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082F01AtanMagnitude = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4897253848192609305781 : Int) * 263100601825000000000 = (4897253848192609305781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082F01AtanArgument = q11EdgeS002G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082F01AtanMagnitude = q11EdgeS002G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G039082F01AtanMagnitude = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (4897253848192609305781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4634153246367609305780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (4897253848192609305781 : Int) = (263100601825000000000 : Int) * 1 * (4897253848192609305781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082F01AtanMagnitude) = N3.frac (263100601825000000000) (4897253848192609305781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082F01AtanReduced = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hInt14 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 4897253848192609305781 = (263100601825000000000 : Int) * 4897253848192609305781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082F01AtanMagnitude) = q11EdgeS002G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082F01AtanIndex_exact : atIdx q11EdgeS002G039082F01AtanReduced = q11EdgeS002G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G039082F01AtanReduced = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4897253848192609305781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4897253848192609305780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 4897253848192609305781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2792449033592609305780 rfl
  have hBridge13 : q11EdgeS002G039082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082F01AtanIndex]
theorem q11EdgeS002G039082F01AtanRatio_exact : (q11EdgeS002G039082F01AtanReduced - (q11EdgeS002G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082F01AtanReduced * ((q11EdgeS002G039082F01AtanIndex : Rat) / 4)) = q11EdgeS002G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G039082F01AtanReduced = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 4897253848192609305781) * (4897253848192609305781 : Int) = (263100601825000000000 : Int) * 4897253848192609305781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082F01AtanReduced - ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (4897253848192609305781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4897253848192609305781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082F01AtanReduced * ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082F01AtanReduced * ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (4897253848192609305781 : Int) = (263100601825000000000 : Int) * 4897253848192609305781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F01AtanReduced - ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F01AtanReduced * ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (4897253848192609305781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082F01AtanRatio = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hInt35 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4897253848192609305781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 4897253848192609305781 = (263100601825000000000 : Int) * 4897253848192609305781 := rfl
  have hBridge38 : ((q11EdgeS002G039082F01AtanReduced - ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F01AtanReduced * ((q11EdgeS002G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082F01AtanDown_exact : rdn q11EdgeS002G039082F01AtanRatio = q11EdgeS002G039082F01AtanDown := by
  have hBridge1 : q11EdgeS002G039082F01AtanRatio = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hInt2 : 0 < (4897253848192609305781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59070283050 : Int) * 4897253848192609305781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011823680652328687950 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((59070283050 : Int)+1) * 4897253848192609305781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3885430167540280617830 rfl
  have hBridge5 : (rdn q11EdgeS002G039082F01AtanRatio) = N3.frac (59070283050) 1099511627776 := root129_rdn_cert (59070283050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59070283050 : Int) * 549755813888 = (29535141525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082F01AtanRatio) = q11EdgeS002G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082F01AtanUp_exact : rup q11EdgeS002G039082F01AtanRatio = q11EdgeS002G039082F01AtanUp := by
  have hBridge1 : q11EdgeS002G039082F01AtanRatio = N3.frac (263100601825000000000) (4897253848192609305781) := rfl
  have hInt2 : 0 < (4897253848192609305781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59070283051 : Int)-1) * 4897253848192609305781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011823680652328687949 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (59070283051 : Int) * 4897253848192609305781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3885430167540280617831 rfl
  have hBridge5 : (rup q11EdgeS002G039082F01AtanRatio) = N3.frac (59070283051) 1099511627776 := root129_rup_cert (59070283051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F01AtanUp = N3.frac (59070283051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59070283051 : Int) * 1099511627776 = (59070283051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082F01AtanRatio) = q11EdgeS002G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082F01AtanH0 : Rat := ((193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G039082F01AtanH1 : Rat := ((641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G039082F01AtanH2 : Rat := ((2121365207899914154695856996585601743650548191387018915774276837458336293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G039082F01AtanH3 : Rat := ((1002532082039585923157333406994013996911875187671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G039082F01AtanH4 : Rat := ((3316695082676114216511359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F01AtanP1 : Rat := ((872324584901779325625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G039082F01AtanP2 : Rat := ((760950181424061606984463282124679781640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G039082F01AtanP3 : Rat := ((663795551141678210341905105137589015059836891281955068603515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G039082F01AtanP4 : Rat := ((579045178609312274359784643959503686713761696134452362768991112012453930816650390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G039082F01AtanP5 : Rat := ((505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G039082F01AtanP6 : Rat := ((440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G039082F01AtanH6_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 6 0 = q11EdgeS002G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082F01AtanH5_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 5 1 = q11EdgeS002G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-872324584901779325625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH6)) = q11EdgeS002G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 5 0 q11EdgeS002G039082F01AtanH6 q11EdgeS002G039082F01AtanH5 q11EdgeS002G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_def56db7cb6e0b24 : q11EdgeS002G039082F01AtanH4 = N3.frac (3316695082676114216511359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanH4_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 4 2 = q11EdgeS002G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH4 = N3.frac (3316695082676114216511359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_def56db7cb6e0b24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-872324584901779325625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-872324584901779325625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH5) = N3.frac (-872324584901779325625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-872324584901779325625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316695082676114216511359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH5)) = N3.frac (3316695082676114216511359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316695082676114216511359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316695082676114216511359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH5)) = q11EdgeS002G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 4 1 q11EdgeS002G039082F01AtanH5 q11EdgeS002G039082F01AtanH4 q11EdgeS002G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dfd18710710761a1 : q11EdgeS002G039082F01AtanH3 = N3.frac (1002532082039585923157333406994013996911875187671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanH3_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 3 3 = q11EdgeS002G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH3 = N3.frac (1002532082039585923157333406994013996911875187671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfd18710710761a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH4 = N3.frac (3316695082676114216511359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_def56db7cb6e0b24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-872324584901779325625 : Int) * (3316695082676114216511359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-321470517915690443957130785490082728796919375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH4) = N3.frac (-321470517915690443957130785490082728796919375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-321470517915690443957130785490082728796919375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002532082039585923157333406994013996911875187671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH4)) = N3.frac (1002532082039585923157333406994013996911875187671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002532082039585923157333406994013996911875187671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002532082039585923157333406994013996911875187671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH4)) = q11EdgeS002G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 3 2 q11EdgeS002G039082F01AtanH4 q11EdgeS002G039082F01AtanH3 q11EdgeS002G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c49321f33f6e665c : q11EdgeS002G039082F01AtanH2 = N3.frac (2121365207899914154695856996585601743650548191387018915774276837458336293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanH2_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 2 4 = q11EdgeS002G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH2 = N3.frac (2121365207899914154695856996585601743650548191387018915774276837458336293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c49321f33f6e665c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH3 = N3.frac (1002532082039585923157333406994013996911875187671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfd18710710761a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-872324584901779325625 : Int) * (1002532082039585923157333406994013996911875187671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-874533382315898366809561799144419140878674408292028643156124694369375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH3) = N3.frac (-874533382315898366809561799144419140878674408292028643156124694369375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-874533382315898366809561799144419140878674408292028643156124694369375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121365207899914154695856996585601743650548191387018915774276837458336293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH3)) = N3.frac (2121365207899914154695856996585601743650548191387018915774276837458336293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121365207899914154695856996585601743650548191387018915774276837458336293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121365207899914154695856996585601743650548191387018915774276837458336293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH3)) = q11EdgeS002G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 2 3 q11EdgeS002G039082F01AtanH3 q11EdgeS002G039082F01AtanH2 q11EdgeS002G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_083413c389e04d83 : q11EdgeS002G039082F01AtanH1 = N3.frac (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanH1_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 1 5 = q11EdgeS002G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH1 = N3.frac (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_083413c389e04d83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH2 = N3.frac (2121365207899914154695856996585601743650548191387018915774276837458336293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c49321f33f6e665c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-872324584901779325625 : Int) * (2121365207899914154695856996585601743650548191387018915774276837458336293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-370103804881273883043019521997409262156408192079529826478695286276544973065712670667200481625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH2) = N3.frac (-370103804881273883043019521997409262156408192079529826478695286276544973065712670667200481625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-370103804881273883043019521997409262156408192079529826478695286276544973065712670667200481625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH2)) = N3.frac (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH2)) = q11EdgeS002G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 1 4 q11EdgeS002G039082F01AtanH2 q11EdgeS002G039082F01AtanH1 q11EdgeS002G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f96473d443474da : q11EdgeS002G039082F01AtanH0 = N3.frac (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanH0_exact : hsum (-q11EdgeS002G039082F01AtanDown ^ 2) 0 6 = q11EdgeS002G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge8 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (-872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F01AtanH0 = N3.frac (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f96473d443474da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F01AtanH1 = N3.frac (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_083413c389e04d83
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-872324584901779325625 : Int) * (641354539233442414071248563992818369183875495038848376481197522743947391975761152424592463766517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-186489777403894865539707984851358401208358672341101666464377244989761619925199421352840880234727946931584982571699375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH1) = N3.frac (-186489777403894865539707984851358401208358672341101666464377244989761619925199421352840880234727946931584982571699375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-186489777403894865539707984851358401208358672341101666464377244989761619925199421352840880234727946931584982571699375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH1)) = N3.frac (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F01AtanDown ^ 2)) * q11EdgeS002G039082F01AtanH1)) = q11EdgeS002G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F01AtanDown ^ 2) 0 5 q11EdgeS002G039082F01AtanH1 q11EdgeS002G039082F01AtanH0 q11EdgeS002G039082F01AtanH1_exact hBridge33
theorem q11EdgeS002G039082F01AtanP0_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_310091cf1c78f83d : q11EdgeS002G039082F01AtanP1 = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP1_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP1 = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_310091cf1c78f83d
  have hBridge2 : q11EdgeS002G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP0 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (872324584901779325625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (872324584901779325625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP0 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 0 q11EdgeS002G039082F01AtanP0 q11EdgeS002G039082F01AtanP1 q11EdgeS002G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5f6636183f61856 : q11EdgeS002G039082F01AtanP2 = N3.frac (760950181424061606984463282124679781640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP2_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP2 = N3.frac (760950181424061606984463282124679781640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5f6636183f61856
  have hBridge2 : q11EdgeS002G039082F01AtanP1 = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_310091cf1c78f83d
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (872324584901779325625 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (760950181424061606984463282124679781640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP1 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (760950181424061606984463282124679781640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760950181424061606984463282124679781640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (760950181424061606984463282124679781640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP1 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 1 q11EdgeS002G039082F01AtanP1 q11EdgeS002G039082F01AtanP2 q11EdgeS002G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c9f2816b815f957 : q11EdgeS002G039082F01AtanP3 = N3.frac (663795551141678210341905105137589015059836891281955068603515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP3_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP3 = N3.frac (663795551141678210341905105137589015059836891281955068603515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c9f2816b815f957
  have hBridge2 : q11EdgeS002G039082F01AtanP2 = N3.frac (760950181424061606984463282124679781640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5f6636183f61856
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760950181424061606984463282124679781640625 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (663795551141678210341905105137589015059836891281955068603515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP2 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (663795551141678210341905105137589015059836891281955068603515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663795551141678210341905105137589015059836891281955068603515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (663795551141678210341905105137589015059836891281955068603515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP2 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 2 q11EdgeS002G039082F01AtanP2 q11EdgeS002G039082F01AtanP3 q11EdgeS002G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d41a952f0dc31db : q11EdgeS002G039082F01AtanP4 = N3.frac (579045178609312274359784643959503686713761696134452362768991112012453930816650390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP4_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP4 = N3.frac (579045178609312274359784643959503686713761696134452362768991112012453930816650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d41a952f0dc31db
  have hBridge2 : q11EdgeS002G039082F01AtanP3 = N3.frac (663795551141678210341905105137589015059836891281955068603515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c9f2816b815f957
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663795551141678210341905105137589015059836891281955068603515625 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (579045178609312274359784643959503686713761696134452362768991112012453930816650390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP3 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (579045178609312274359784643959503686713761696134452362768991112012453930816650390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (579045178609312274359784643959503686713761696134452362768991112012453930816650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (579045178609312274359784643959503686713761696134452362768991112012453930816650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP3 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 3 q11EdgeS002G039082F01AtanP3 q11EdgeS002G039082F01AtanP4 q11EdgeS002G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c18128ddb75457f : q11EdgeS002G039082F01AtanP5 = N3.frac (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP5_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP5 = N3.frac (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c18128ddb75457f
  have hBridge2 : q11EdgeS002G039082F01AtanP4 = N3.frac (579045178609312274359784643959503686713761696134452362768991112012453930816650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d41a952f0dc31db
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (579045178609312274359784643959503686713761696134452362768991112012453930816650390625 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP4 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP4 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 4 q11EdgeS002G039082F01AtanP4 q11EdgeS002G039082F01AtanP5 q11EdgeS002G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_812cecb1c055e549 : q11EdgeS002G039082F01AtanP6 = N3.frac (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanP6_exact : (q11EdgeS002G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G039082F01AtanP6 = N3.frac (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_812cecb1c055e549
  have hBridge2 : q11EdgeS002G039082F01AtanP5 = N3.frac (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c18128ddb75457f
  have hBridge3 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29535141525 : Int) * (29535141525 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (872324584901779325625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F01AtanDown ^ 2) = (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanDown) := pow_two q11EdgeS002G039082F01AtanDown
  have hBridge10 : (q11EdgeS002G039082F01AtanDown ^ 2) = N3.frac (872324584901779325625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505115345069744998929706303988763741209080463070057860167359880912469940671008874608610019779205322265625 : Int) * (872324584901779325625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F01AtanP5 * (q11EdgeS002G039082F01AtanDown ^ 2)) = N3.frac (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F01AtanP5 * (q11EdgeS002G039082F01AtanDown ^ 2)) = q11EdgeS002G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F01AtanDown ^ 2) 5 q11EdgeS002G039082F01AtanP5 q11EdgeS002G039082F01AtanP6 q11EdgeS002G039082F01AtanP5_exact hBridge19
def q11EdgeS002G039082F01AtanSeries : QI := ⟨((22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Rat) / (1001 * 2 ^ 507)), ((22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G039082F01AtanShifted : QI := ⟨((22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Rat) / (1001 * 2 ^ 507)), ((22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G039082F01AtanPositive : QI := ⟨((60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G039082F01AtanValue : QI := ⟨((417023819009 : Rat) / 274877906944), ((834047638019 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c96398113c2288cf : q11EdgeS002G039082F01AtanSeries.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_798c52362be0baca : q11EdgeS002G039082F01AtanSeries.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanSeries_exact : atser q11EdgeS002G039082F01AtanRatio = q11EdgeS002G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082F01AtanRatio q11EdgeS002G039082F01AtanDown q11EdgeS002G039082F01AtanUp q11EdgeS002G039082F01AtanH0 q11EdgeS002G039082F01AtanP6 q11EdgeS002G039082F01AtanSeries
    q11EdgeS002G039082F01AtanDown_exact q11EdgeS002G039082F01AtanUp_exact q11EdgeS002G039082F01AtanH0_exact q11EdgeS002G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01AtanDown = N3.frac (29535141525) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082F01AtanUp = N3.frac (59070283051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F01AtanH0 = N3.frac (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f96473d443474da
  have hBridge7 : q11EdgeS002G039082F01AtanP6 = N3.frac (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_812cecb1c055e549
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29535141525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29535141525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (29535141525 : Int) * (193986596758428098692571401628656370430224596452512619513184812651133155270013054471696663223838136330963477753660289873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (5729421589213280131421763813269981396249508593760973159170390045131828192519635152419095055186322110227250555060545748171579276325 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) = N3.frac (5729421589213280131421763813269981396249508593760973159170390045131828192519635152419095055186322110227250555060545748171579276325) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29535141525 : Int) * (440624533715484332417270310594722768814793386095092187840101872766712224454269950154650041255069584051056952536106109619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) = N3.frac (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat)) = N3.frac (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5729421589213280131421763813269981396249508593760973159170390045131828192519635152419095055186322110227250555060545748171579276325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) - ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat))) = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5729421589213280131421763813269981396249508593760973159170390045131828192519635152419095055186322110227250555060545748171579276325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13013907962673963841864223977595843895084779171952514875779292882582388858204428868372284605315568788670849918989101620018482208251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22510948494636602714372427862006239845011645324633873692204089732025736213114493001222264398567180191676769302125861564284316840677989169959768471311661025 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) + ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat))) = N3.frac (22510948494636602714372427862006239845011645324633873692204089732025736213114493001222264398567180191676769302125861564284316840677989169959768471311661025) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59070283051 : Int) * 549755813888 - (29535141525 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G039082F01AtanUp - q11EdgeS002G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((22510948494636602714372427862006239845011645324633873692204089732025736213114493001222264398567180191676769302125861564284316840677989169959768471311661025 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) + ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F01AtanUp - q11EdgeS002G039082F01AtanDown)) = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082F01AtanSeries.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c96398113c2288cf
  have hBridge52 : q11EdgeS002G039082F01AtanSeries.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_798c52362be0baca
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) - ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat))) = q11EdgeS002G039082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanH0) + ((q11EdgeS002G039082F01AtanDown * q11EdgeS002G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F01AtanUp - q11EdgeS002G039082F01AtanDown)) = q11EdgeS002G039082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8c1abc665d438c7c : q11EdgeS002G039082F01AtanShifted.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a55ea72ef8033f1 : q11EdgeS002G039082F01AtanShifted.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanShifted_exact : atanS q11EdgeS002G039082F01AtanReduced = q11EdgeS002G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082F01AtanReduced q11EdgeS002G039082F01AtanRatio q11EdgeS002G039082F01AtanIndex q11EdgeS002G039082F01AtanSeries q11EdgeS002G039082F01AtanShifted
    q11EdgeS002G039082F01AtanIndex_exact q11EdgeS002G039082F01AtanRatio_exact q11EdgeS002G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01AtanSeries.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c96398113c2288cf
  have hBridge5 : q11EdgeS002G039082F01AtanSeries.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_798c52362be0baca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082F01AtanSeries.lo) = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082F01AtanSeries.hi) = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082F01AtanShifted.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1abc665d438c7c
  have hBridge17 : q11EdgeS002G039082F01AtanShifted.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a55ea72ef8033f1
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082F01AtanSeries.lo) = q11EdgeS002G039082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082F01AtanSeries.hi) = q11EdgeS002G039082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3415bbd0d3ea0ec7 : q11EdgeS002G039082F01AtanPositive.lo = N3.frac (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69bf875b5596c977 : q11EdgeS002G039082F01AtanPositive.hi = N3.frac (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F01AtanPositive_exact : atanP q11EdgeS002G039082F01AtanMagnitude = q11EdgeS002G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082F01AtanMagnitude q11EdgeS002G039082F01AtanReduced q11EdgeS002G039082F01AtanShifted q11EdgeS002G039082F01AtanPositive
    q11EdgeS002G039082F01AtanReduced_exact q11EdgeS002G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01AtanMagnitude = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (4897253848192609305781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4634153246367609305780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082F01AtanShifted.lo = N3.frac (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1abc665d438c7c
  have hBridge24 : q11EdgeS002G039082F01AtanShifted.hi = N3.frac (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a55ea72ef8033f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (22510948495018056608277006502583996049482221432062382815837834375825787008596060031319747966162447087326983592058843346273150828656302576167650255197353953 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F01AtanShifted.hi) = N3.frac (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (22510948494636600710230601610215808197921152774873913849148097251338445343103389083534380235085134462344940083528268108973429316356339687113508400510879775 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F01AtanShifted.lo) = N3.frac (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082F01AtanPositive.lo = N3.frac (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3415bbd0d3ea0ec7
  have hBridge46 : q11EdgeS002G039082F01AtanPositive.hi = N3.frac (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69bf875b5596c977
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F01AtanShifted.hi) = q11EdgeS002G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F01AtanShifted.lo) = q11EdgeS002G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082F01AtanValue_exact : atanI q11EdgeS002G039082F01AtanArgument = q11EdgeS002G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082F01AtanArgument q11EdgeS002G039082F01AtanMagnitude q11EdgeS002G039082F01AtanPositive q11EdgeS002G039082F01AtanValue
    q11EdgeS002G039082F01AtanMagnitude_exact q11EdgeS002G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01AtanArgument = N3.frac (4897253848192609305781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (4897253848192609305781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897253848192609305781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F01AtanPositive.lo = N3.frac (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3415bbd0d3ea0ec7
  have hBridge10 : q11EdgeS002G039082F01AtanPositive.hi = N3.frac (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69bf875b5596c977
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668095276036 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9765934819677015021339810410697203839055334105464813113334286821848225557520553520672307702697016507026215440099684551154299413874788999557772613105331749133473697234944 rfl
  have hInt13 : (60682433934007482577414903748939154312648718171416513161942500710442414902516673223558271099892819067580397024439926169210649296440386170691487135672561222963673691764719 : Int) * 1099511627776 < ((1668095276036 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30232405005811730240906318575196677403240304176872929248393919470439737457629339416805150334634893421050415062972674226680496408908795942414662153947468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G039082F01AtanPositive.lo) = N3.frac (1668095276036) 1099511627776 := root129_rdn_cert (1668095276036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668095276038 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9766145189072174050383866278953481820940486880267401790440316826848009241500955232000984632272062388712943244739359667956007071019880519164696147709703023354471207927807 rfl
  have hInt17 : (60682433934043861046895749186123561754662107616202976144841766637267401426357314887094578900796711902417591625544494886836922027994364420522256369177813126135755103881233 : Int) * 1099511627776 ≤ (1668095276038 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30232194636416571211862262706940399421355151402070340571287889465439953773648937705476473405059847539363687258332999109878788751763704422807738619343096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G039082F01AtanPositive.hi) = N3.frac (1668095276038) 1099511627776 := root129_rup_cert (1668095276038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082F01AtanValue.lo = N3.frac (417023819009) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G039082F01AtanValue.hi = N3.frac (834047638019) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668095276036 : Int) * 274877906944 = (417023819009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082F01AtanPositive.lo) = q11EdgeS002G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668095276038 : Int) * 549755813888 = (834047638019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082F01AtanPositive.hi) = q11EdgeS002G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082F01 : EV := ⟨⟨((469944435315 : Rat) / 274877906944), ((939888870633 : Rat) / 549755813888)⟩, ⟨((2987504213619 : Rat) / 2199023255552), ((2987504213621 : Rat) / 2199023255552)⟩, ⟨((417023819009 : Rat) / 274877906944), ((834047638019 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G039082F01AtU_exact : edge q11EdgeS002G039082F01U q11EdgeS002G039082Y = q11EdgeS002G039082F01 := by
  refine q11Edge082_exact q11EdgeS002G039082F01U q11EdgeS002G039082Y q11EdgeS002G039082F01LogArgument q11EdgeS002G039082F01AtanArgument q11EdgeS002G039082F01LogValue q11EdgeS002G039082F01AtanValue q11EdgeS002G039082F01
    q11EdgeS002G039082F01LogArgument_exact q11EdgeS002G039082F01AtanArgument_exact q11EdgeS002G039082F01LogValue_exact q11EdgeS002G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F01U = N3.frac (4897253848192609305781) (1260559970508674845000) := rfl
  have hBridge5 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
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
  have hInt17 : 0 < (1260559970508674845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260559970508674844999 rfl
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (4897253848192609305781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897253848192609305781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082F01LogValue.lo = N3.frac (2987504213619) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082F01LogValue.hi = N3.frac (2987504213621) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2987504213619 : Int) * (2199023255552 : Int) = (2987504213619 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) = N3.frac (2987504213619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2987504213621 : Int) * (2199023255552 : Int) = (2987504213621 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) = N3.frac (2987504213621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082F01AtanValue.lo = N3.frac (417023819009) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G039082F01AtanValue.hi = N3.frac (834047638019) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2987504213619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788480958067 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (788480958067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4897253848192609305781 : Int) * (788480958067 : Int) * (2772000690166519267109308989440000 : Int) = (3861391406120211161770822641685327 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (3861391406120211161770822641685327) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (417023819009 : Int) * (1082812769596296588714573824 : Int) = (342872555489461797160703125 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.lo) = N3.frac (342872555489461797160703125) (1082812769596296588714573824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3861391406120211161770822641685327 : Int) * 1082812769596296588714573824 + (342872555489461797160703125 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (4739145148173233362502222641685327 : Int) * 2772000690166519267109308989440000 * 1082812769596296588714573824 := rfl
  have hBridge57 : ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.lo)) = N3.frac (4739145148173233362502222641685327) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2987504213621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788480958069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (788480958069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4897253848192609305781 : Int) * (788480958069 : Int) * (2772000690166519267109308989440000 : Int) = (3861391406130005669467207860296889 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (3861391406130005669467207860296889) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (834047638019 : Int) * (2165625539192593177429147648 : Int) = (685745110979745783702109375 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.hi) = N3.frac (685745110979745783702109375) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (163058864127442309829959352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3861391406130005669467207860296889 : Int) * 2165625539192593177429147648 + (685745110979745783702109375 : Int) * 2772000690166519267109308989440000) * (163058864127442309829959352320000 : Int) = (278773244010828251329759285899817 : Int) * 2772000690166519267109308989440000 * 2165625539192593177429147648 := rfl
  have hBridge77 : ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.hi)) = N3.frac (278773244010828251329759285899817) (163058864127442309829959352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1879777741260 : Int) * 2772000690166519267109308989440000 ≤ (4739145148173233362502222641685327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2303846034921235488460289450442752 rfl
  have hInt80 : (4739145148173233362502222641685327 : Int) * 1099511627776 < ((1879777741260 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468154655245283778649019538997247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.lo))) = N3.frac (1879777741260) 1099511627776 := root129_rdn_cert (1879777741260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (163058864127442309829959352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1879777741266 : Int)-1) * 163058864127442309829959352320000 < (278773244010828251329759285899817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21773315795971459107217045716991 rfl
  have hInt84 : (278773244010828251329759285899817 : Int) * 1099511627776 ≤ (1879777741266 : Int) * 163058864127442309829959352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141285548331470850722742306603008 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.hi))) = N3.frac (1879777741266) 1099511627776 := root129_rup_cert (1879777741266 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082F01.g.lo = N3.frac (469944435315) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1879777741260 : Int) * 274877906944 = (469944435315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.lo))) = q11EdgeS002G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082F01.g.hi = N3.frac (939888870633) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1879777741266 : Int) * 549755813888 = (939888870633 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F01AtanValue.hi))) = q11EdgeS002G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082F01.l.lo = N3.frac (2987504213619) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2987504213619 : Int) * 2199023255552 = (2987504213619 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.lo) = q11EdgeS002G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082F01.l.hi = N3.frac (2987504213621) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2987504213621 : Int) * 2199023255552 = (2987504213621 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F01LogValue.hi) = q11EdgeS002G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082F01.a.lo = N3.frac (417023819009) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417023819009 : Int) * 274877906944 = (417023819009 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G039082F01AtanValue.lo = q11EdgeS002G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082F01.a.hi = N3.frac (834047638019) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834047638019 : Int) * 549755813888 = (834047638019 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G039082F01AtanValue.hi = q11EdgeS002G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082F01_exact : edge (q11EdgeS002G039082X + frequencyEdge 1) q11EdgeS002G039082Y = q11EdgeS002G039082F01 := by
  rw [q11EdgeS002G039082F01U_exact]
  exact q11EdgeS002G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
