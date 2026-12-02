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
def q11EdgeS002G039082F02U : Rat := ((6157813818701284150781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082F02LogArgument : Rat := ((37987892952469168785869699043852628342909961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082F02AtanArgument : Rat := ((6157813818701284150781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082F02U_exact : q11EdgeS002G039082X + frequencyEdge 2 = q11EdgeS002G039082F02U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 2 + (5 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (6157813818701284150781 : Int) * 1260559970508674845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G039082X + frequencyEdge 2) = N3.frac (6157813818701284150781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082F02U = N3.frac (6157813818701284150781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6157813818701284150781 : Int) * 1260559970508674845000 = (6157813818701284150781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X + frequencyEdge 2) = q11EdgeS002G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082F02LogArgument_exact : q11EdgeS002G039082F02U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082F02LogArgument := by
  have hBridge1 : q11EdgeS002G039082F02U = N3.frac (6157813818701284150781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6157813818701284150781 : Int) * (6157813818701284150781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (37918671025788491592539074043852628342909961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082F02U * q11EdgeS002G039082F02U) = N3.frac (37918671025788491592539074043852628342909961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02U ^ 2) = (q11EdgeS002G039082F02U * q11EdgeS002G039082F02U) := pow_two q11EdgeS002G039082F02U
  have hBridge8 : (q11EdgeS002G039082F02U ^ 2) = N3.frac (37918671025788491592539074043852628342909961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37918671025788491592539074043852628342909961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082F02U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082F02LogArgument = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 = (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082F02U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082F02AtanArgument_exact : q11EdgeS002G039082F02U / q11EdgeS002G039082Y = q11EdgeS002G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G039082F02U = N3.frac (6157813818701284150781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6157813818701284150781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (6157813818701284150781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082F02U / q11EdgeS002G039082Y) = N3.frac (6157813818701284150781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082F02AtanArgument = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157813818701284150781 : Int) * 263100601825000000000 = (6157813818701284150781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082F02U / q11EdgeS002G039082Y) = q11EdgeS002G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082F02LogK : Int := 5
def q11EdgeS002G039082F02LogDown : Rat := ((821425214921 : Rat) / 1099511627776)
def q11EdgeS002G039082F02LogUp : Rat := ((410712607461 : Rat) / 549755813888)
def q11EdgeS002G039082F02LogY : Rat := ((-278086412855 : Rat) / 1920936842697)
theorem q11EdgeS002G039082F02LogK_exact : logRed q11EdgeS002G039082F02LogArgument = q11EdgeS002G039082F02LogK := by
  have hBridge1 : q11EdgeS002G039082F02LogArgument = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-68469218258956389932614020695503687684359 : Int) * 37987892952469168785869699043852628342909961 + (1636867595484426878448164055331507188336229 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082F02LogArgument.num = (37987892952469168785869699043852628342909961 : Int) ∧ q11EdgeS002G039082F02LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-68469218258956389932614020695503687684359) (1636867595484426878448164055331507188336229) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37987892952469168785869699043852628342909961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37987892952469168785869699043852628342909961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37987892952469168785869699043852628342909961 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37987892952469168785869699043852628342909961 : Int) * 1 * (25424183027981299119434550366972384400000000 : Int) = (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082F02LogArgument / pow2z (4 : Int)) = N3.frac (37987892952469168785869699043852628342909961) (25424183027981299119434550366972384400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25424183027981299119434550366972384400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25424183027981299119434550366972384399999999 rfl
  have hInt41 : (4 : Int) * 25424183027981299119434550366972384400000000 < (37987892952469168785869699043852628342909961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12266946745482309879870895663668347428729882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37987892952469168785869699043852628342909961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G039082F02LogDown_exact : rdn (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK) = q11EdgeS002G039082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogArgument = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37987892952469168785869699043852628342909961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK) = N3.frac (37987892952469168785869699043852628342909961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50848366055962598238869100733944768800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821425214921 : Int) * 50848366055962598238869100733944768800000000 ≤ (37987892952469168785869699043852628342909961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49055998304655217175053643885229462914676736 rfl
  have hInt18 : (37987892952469168785869699043852628342909961 : Int) * 1099511627776 < ((821425214921 : Int)+1) * 50848366055962598238869100733944768800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1792367751307381063815456848715305885323263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK)) = N3.frac (821425214921) 1099511627776 := root129_rdn_cert (821425214921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F02LogDown = N3.frac (821425214921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821425214921 : Int) * 1099511627776 = (821425214921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK)) = q11EdgeS002G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F02LogUp_exact : rup (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK) = q11EdgeS002G039082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogArgument = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37987892952469168785869699043852628342909961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (37987892952469168785869699043852628342909961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK) = N3.frac (37987892952469168785869699043852628342909961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50848366055962598238869100733944768800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821425214922 : Int)-1) * 50848366055962598238869100733944768800000000 < (37987892952469168785869699043852628342909961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49055998304655217175053643885229462914676735 rfl
  have hInt18 : (37987892952469168785869699043852628342909961 : Int) * 1099511627776 ≤ (821425214922 : Int) * 50848366055962598238869100733944768800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792367751307381063815456848715305885323264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK)) = N3.frac (821425214922) 1099511627776 := root129_rup_cert (821425214922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F02LogUp = N3.frac (410712607461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821425214922 : Int) * 549755813888 = (410712607461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082F02LogArgument / pow2z q11EdgeS002G039082F02LogK)) = q11EdgeS002G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F02LogY_exact : logCoordinate q11EdgeS002G039082F02LogDown = q11EdgeS002G039082F02LogY := by
  have hBridge1 : q11EdgeS002G039082F02LogDown = N3.frac (821425214921) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821425214921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278086412855 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082F02LogDown - (1 : Rat)) = N3.frac (-278086412855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821425214921 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1920936842697 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082F02LogDown + (1 : Rat)) = N3.frac (1920936842697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-278086412855 : Int) * 1099511627776 * (1920936842697 : Int) = (-278086412855 : Int) * 1099511627776 * (1920936842697 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082F02LogDown - (1 : Rat)) / (q11EdgeS002G039082F02LogDown + (1 : Rat))) = N3.frac (-278086412855) (1920936842697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082F02LogDown = ((q11EdgeS002G039082F02LogDown - (1 : Rat)) / (q11EdgeS002G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082F02LogDown = N3.frac (-278086412855) (1920936842697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt23 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-278086412855 : Int) * 1920936842697 = (-278086412855 : Int) * 1920936842697 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082F02LogDown = q11EdgeS002G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082F02LogH0 : Rat := ((17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916 : Rat) / 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591)
def q11EdgeS002G039082F02LogH1 : Rat := ((1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413 : Rat) / 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599)
def q11EdgeS002G039082F02LogH2 : Rat := ((1309203427965943520895544285060776099307723807151690433998090029741684283936 : Rat) / 6447895524409275004498414978837366973408917453312861937309251390280455746555)
def q11EdgeS002G039082F02LogH3 : Rat := ((50753399965712249952171410904852478331469195167197 : Rat) / 349479588144800348565976464811221244526343207977679)
def q11EdgeS002G039082F02LogH4 : Rat := ((1529110013595146730660412 : Rat) / 13529993963312636048190633)
def q11EdgeS002G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F02LogP1 : Rat := ((77332053014561509251025 : Rat) / 3689998353630718922233809)
def q11EdgeS002G039082F02LogP2 : Rat := ((5980246423446951810532548760317686656463550625 : Rat) / 13616087849797416177895186940696931604922462648481)
def q11EdgeS002G039082F02LogP3 : Rat := ((462464733458141533718980977215378723160269979166704318536655920640625 : Rat) / 50243341748643701333753882951979482909679876259580742368643517326860694129)
def q11EdgeS002G039082F02LogP4 : Rat := ((35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625 : Rat) / 185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361)
def q11EdgeS002G039082F02LogP5 : Rat := ((2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625 : Rat) / 684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049)
def q11EdgeS002G039082F02LogP6 : Rat := ((213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625 : Rat) / 2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641)
theorem q11EdgeS002G039082F02LogH6_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 6 0 = q11EdgeS002G039082F02LogH6 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082F02LogH5_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 5 1 = q11EdgeS002G039082F02LogH5 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3689998353630718922233809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH6)) = q11EdgeS002G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 5 0 q11EdgeS002G039082F02LogH6 q11EdgeS002G039082F02LogH5 q11EdgeS002G039082F02LogH6_exact hBridge32
theorem q11EdgeS002G039082F02LogH4_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 4 2 = q11EdgeS002G039082F02LogH4 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH4 = N3.frac (1529110013595146730660412) (13529993963312636048190633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40589981889937908144571899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (1 : Int) * (40589981889937908144571899 : Int) = (77332053014561509251025 : Int) * 3689998353630718922233809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH5) = N3.frac (77332053014561509251025) (40589981889937908144571899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40589981889937908144571899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13529993963312636048190633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40589981889937908144571899 + (77332053014561509251025 : Int) * 9) * (13529993963312636048190633 : Int) = (1529110013595146730660412 : Int) * 9 * 40589981889937908144571899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH5)) = N3.frac (1529110013595146730660412) (13529993963312636048190633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13529993963312636048190633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13529993963312636048190633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1529110013595146730660412 : Int) * 13529993963312636048190633 = (1529110013595146730660412 : Int) * 13529993963312636048190633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH5)) = q11EdgeS002G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 4 1 q11EdgeS002G039082F02LogH5 q11EdgeS002G039082F02LogH4 q11EdgeS002G039082F02LogH5_exact hBridge32
theorem q11EdgeS002G039082F02LogH3_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 3 3 = q11EdgeS002G039082F02LogH3 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH3 = N3.frac (50753399965712249952171410904852478331469195167197) (349479588144800348565976464811221244526343207977679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH4 = N3.frac (1529110013595146730660412) (13529993963312636048190633) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13529993963312636048190633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49925655449257192652282352115888749218049029711097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (1529110013595146730660412 : Int) * (49925655449257192652282352115888749218049029711097 : Int) = (118249216636436757127008398423389873345737922300 : Int) * 3689998353630718922233809 * 13529993963312636048190633 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH4) = N3.frac (118249216636436757127008398423389873345737922300) (49925655449257192652282352115888749218049029711097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49925655449257192652282352115888749218049029711097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349479588144800348565976464811221244526343207977679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49925655449257192652282352115888749218049029711097 + (118249216636436757127008398423389873345737922300 : Int) * 7) * (349479588144800348565976464811221244526343207977679 : Int) = (50753399965712249952171410904852478331469195167197 : Int) * 7 * 49925655449257192652282352115888749218049029711097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH4)) = N3.frac (50753399965712249952171410904852478331469195167197) (349479588144800348565976464811221244526343207977679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349479588144800348565976464811221244526343207977679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349479588144800348565976464811221244526343207977679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50753399965712249952171410904852478331469195167197 : Int) * 349479588144800348565976464811221244526343207977679 = (50753399965712249952171410904852478331469195167197 : Int) * 349479588144800348565976464811221244526343207977679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH4)) = q11EdgeS002G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 3 2 q11EdgeS002G039082F02LogH4 q11EdgeS002G039082F02LogH3 q11EdgeS002G039082F02LogH4_exact hBridge32
theorem q11EdgeS002G039082F02LogH2_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 2 4 = q11EdgeS002G039082F02LogH2 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH2 = N3.frac (1309203427965943520895544285060776099307723807151690433998090029741684283936) (6447895524409275004498414978837366973408917453312861937309251390280455746555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH3 = N3.frac (50753399965712249952171410904852478331469195167197) (349479588144800348565976464811221244526343207977679) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349479588144800348565976464811221244526343207977679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1289579104881855000899682995767473394681783490662572387461850278056091149311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (50753399965712249952171410904852478331469195167197 : Int) * (1289579104881855000899682995767473394681783490662572387461850278056091149311 : Int) = (3924864616817703999172257858660540925188063297823609307247950337118626925 : Int) * 3689998353630718922233809 * 349479588144800348565976464811221244526343207977679 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH3) = N3.frac (3924864616817703999172257858660540925188063297823609307247950337118626925) (1289579104881855000899682995767473394681783490662572387461850278056091149311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1289579104881855000899682995767473394681783490662572387461850278056091149311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6447895524409275004498414978837366973408917453312861937309251390280455746555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1289579104881855000899682995767473394681783490662572387461850278056091149311 + (3924864616817703999172257858660540925188063297823609307247950337118626925 : Int) * 5) * (6447895524409275004498414978837366973408917453312861937309251390280455746555 : Int) = (1309203427965943520895544285060776099307723807151690433998090029741684283936 : Int) * 5 * 1289579104881855000899682995767473394681783490662572387461850278056091149311 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH3)) = N3.frac (1309203427965943520895544285060776099307723807151690433998090029741684283936) (6447895524409275004498414978837366973408917453312861937309251390280455746555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6447895524409275004498414978837366973408917453312861937309251390280455746555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6447895524409275004498414978837366973408917453312861937309251390280455746555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1309203427965943520895544285060776099307723807151690433998090029741684283936 : Int) * 6447895524409275004498414978837366973408917453312861937309251390280455746555 = (1309203427965943520895544285060776099307723807151690433998090029741684283936 : Int) * 6447895524409275004498414978837366973408917453312861937309251390280455746555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH3)) = q11EdgeS002G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 2 3 q11EdgeS002G039082F02LogH3 q11EdgeS002G039082F02LogH2 q11EdgeS002G039082F02LogH3_exact hBridge32
theorem q11EdgeS002G039082F02LogH1_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 1 5 = q11EdgeS002G039082F02LogH1 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH1 = N3.frac (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413) (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH2 = N3.frac (1309203427965943520895544285060776099307723807151690433998090029741684283936) (6447895524409275004498414978837366973408917453312861937309251390280455746555) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6447895524409275004498414978837366973408917453312861937309251390280455746555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (1309203427965943520895544285060776099307723807151690433998090029741684283936 : Int) * (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) = (20248677779661600876140113378866034806482644327690387599521654677777138099974030739919783359806880 : Int) * 3689998353630718922233809 * 6447895524409275004498414978837366973408917453312861937309251390280455746555 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH2) = N3.frac (20248677779661600876140113378866034806482644327690387599521654677777138099974030739919783359806880) (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 + (20248677779661600876140113378866034806482644327690387599521654677777138099974030739919783359806880 : Int) * 3) * (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) = (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413 : Int) * 3 * 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH2)) = N3.frac (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413) (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413 : Int) * 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 = (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413 : Int) * 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH2)) = q11EdgeS002G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 1 4 q11EdgeS002G039082F02LogH2 q11EdgeS002G039082F02LogH1 q11EdgeS002G039082F02LogH2_exact hBridge32
theorem q11EdgeS002G039082F02LogH0_exact : hsum (q11EdgeS002G039082F02LogY ^ 2) 0 6 = q11EdgeS002G039082F02LogH0 := by
  have hBridge1 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt2 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge6 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge8 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F02LogH0 = N3.frac (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916) (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F02LogH1 = N3.frac (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413) (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599) := rfl
  have hInt19 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77332053014561509251025 : Int) * (1606430269076535319566462612400586542301364445448442118160439392842709902572131664630650309450225413 : Int) * (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) = (124228550732422939613370172804302815743141787086591970514892870488867747223390876631230146831744779770884125333171051298325 : Int) * 3689998353630718922233809 * 4758544773890621156070967497065161522484645403362255191682753214494798293416472901672191578271255599 := rfl
  have hBridge23 : ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH1) = N3.frac (124228550732422939613370172804302815743141787086591970514892870488867747223390876631230146831744779770884125333171051298325) (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 + (124228550732422939613370172804302815743141787086591970514892870488867747223390876631230146831744779770884125333171051298325 : Int) * 1) * (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) = (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916 : Int) * 1 * 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH1)) = N3.frac (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916) (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916 : Int) * 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 = (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916 : Int) * 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F02LogY ^ 2) * q11EdgeS002G039082F02LogH1)) = q11EdgeS002G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 0 5 q11EdgeS002G039082F02LogH1 q11EdgeS002G039082F02LogH0 q11EdgeS002G039082F02LogH1_exact hBridge32
theorem q11EdgeS002G039082F02LogP0_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F02LogP0 := by
  have hBridge1 : q11EdgeS002G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082F02LogP1_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F02LogP1 := by
  have hBridge1 : q11EdgeS002G039082F02LogP1 = N3.frac (77332053014561509251025) (3689998353630718922233809) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77332053014561509251025 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP0 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77332053014561509251025 : Int) * 3689998353630718922233809 = (77332053014561509251025 : Int) * 3689998353630718922233809 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP0 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 0 q11EdgeS002G039082F02LogP0 q11EdgeS002G039082F02LogP1 q11EdgeS002G039082F02LogP0_exact hBridge19
theorem q11EdgeS002G039082F02LogP2_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F02LogP2 := by
  have hBridge1 : q11EdgeS002G039082F02LogP2 = N3.frac (5980246423446951810532548760317686656463550625) (13616087849797416177895186940696931604922462648481) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP1 = N3.frac (77332053014561509251025) (3689998353630718922233809) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13616087849797416177895186940696931604922462648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77332053014561509251025 : Int) * (77332053014561509251025 : Int) * (13616087849797416177895186940696931604922462648481 : Int) = (5980246423446951810532548760317686656463550625 : Int) * 3689998353630718922233809 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP1 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (5980246423446951810532548760317686656463550625) (13616087849797416177895186940696931604922462648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13616087849797416177895186940696931604922462648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13616087849797416177895186940696931604922462648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5980246423446951810532548760317686656463550625 : Int) * 13616087849797416177895186940696931604922462648481 = (5980246423446951810532548760317686656463550625 : Int) * 13616087849797416177895186940696931604922462648481 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP1 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 1 q11EdgeS002G039082F02LogP1 q11EdgeS002G039082F02LogP2 q11EdgeS002G039082F02LogP1_exact hBridge19
theorem q11EdgeS002G039082F02LogP3_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F02LogP3 := by
  have hBridge1 : q11EdgeS002G039082F02LogP3 = N3.frac (462464733458141533718980977215378723160269979166704318536655920640625) (50243341748643701333753882951979482909679876259580742368643517326860694129) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP2 = N3.frac (5980246423446951810532548760317686656463550625) (13616087849797416177895186940696931604922462648481) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (13616087849797416177895186940696931604922462648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50243341748643701333753882951979482909679876259580742368643517326860694129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5980246423446951810532548760317686656463550625 : Int) * (77332053014561509251025 : Int) * (50243341748643701333753882951979482909679876259580742368643517326860694129 : Int) = (462464733458141533718980977215378723160269979166704318536655920640625 : Int) * 13616087849797416177895186940696931604922462648481 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP2 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (462464733458141533718980977215378723160269979166704318536655920640625) (50243341748643701333753882951979482909679876259580742368643517326860694129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50243341748643701333753882951979482909679876259580742368643517326860694129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50243341748643701333753882951979482909679876259580742368643517326860694129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462464733458141533718980977215378723160269979166704318536655920640625 : Int) * 50243341748643701333753882951979482909679876259580742368643517326860694129 = (462464733458141533718980977215378723160269979166704318536655920640625 : Int) * 50243341748643701333753882951979482909679876259580742368643517326860694129 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP2 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 2 q11EdgeS002G039082F02LogP2 q11EdgeS002G039082F02LogP3 q11EdgeS002G039082F02LogP2_exact hBridge19
theorem q11EdgeS002G039082F02LogP4_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F02LogP4 := by
  have hBridge1 : q11EdgeS002G039082F02LogP4 = N3.frac (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625) (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP3 = N3.frac (462464733458141533718980977215378723160269979166704318536655920640625) (50243341748643701333753882951979482909679876259580742368643517326860694129) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (50243341748643701333753882951979482909679876259580742368643517326860694129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462464733458141533718980977215378723160269979166704318536655920640625 : Int) * (77332053014561509251025 : Int) * (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 : Int) = (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625 : Int) * 50243341748643701333753882951979482909679876259580742368643517326860694129 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP3 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625) (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625 : Int) * 185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 = (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625 : Int) * 185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP3 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 3 q11EdgeS002G039082F02LogP3 q11EdgeS002G039082F02LogP4 q11EdgeS002G039082F02LogP3_exact hBridge19
theorem q11EdgeS002G039082F02LogP5_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F02LogP5 := by
  have hBridge1 : q11EdgeS002G039082F02LogP5 = N3.frac (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625) (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP4 = N3.frac (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625) (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35763347285150058861581062818864183306860057544425697921778107052776940032100799181937890625 : Int) * (77332053014561509251025 : Int) * (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 : Int) = (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625 : Int) * 185397848333400824262505227158382916460440730001126825649977397967329803639602840324890580971607361 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP4 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625) (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625 : Int) * 684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 = (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625 : Int) * 684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP4 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 4 q11EdgeS002G039082F02LogP4 q11EdgeS002G039082F02LogP5 q11EdgeS002G039082F02LogP4_exact hBridge19
theorem q11EdgeS002G039082F02LogP6_exact : (q11EdgeS002G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F02LogP6 := by
  have hBridge1 : q11EdgeS002G039082F02LogP6 = N3.frac (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625) (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641) := rfl
  have hBridge2 : q11EdgeS002G039082F02LogP5 = N3.frac (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625) (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049) := rfl
  have hBridge3 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hInt4 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge8 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge10 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge9.trans hBridge8
  have hInt11 : (684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2765653068233398777177238814422970349482659702714452030527153074053734146406564913873205048273787471422912119140625 : Int) * (77332053014561509251025 : Int) * (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 : Int) = (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625 : Int) * 684117755116926767502796477862066687095055364348095258978437709886741678986662696784353622707469319344564682183575387468049 * 3689998353630718922233809 := rfl
  have hBridge15 : (q11EdgeS002G039082F02LogP5 * (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625) (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625 : Int) * 2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 = (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625 : Int) * 2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 := rfl
  have hBridge19 : (q11EdgeS002G039082F02LogP5 * (q11EdgeS002G039082F02LogY ^ 2)) = q11EdgeS002G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02LogY ^ 2) 5 q11EdgeS002G039082F02LogP5 q11EdgeS002G039082F02LogP6 q11EdgeS002G039082F02LogP5_exact hBridge19
def q11EdgeS002G039082F02LogPositive : QI := ⟨((3490020788117 : Rat) / 1099511627776), ((1745010394087 : Rat) / 549755813888)⟩
theorem q11EdgeS002G039082F02LogPositive_exact : logPos q11EdgeS002G039082F02LogArgument q11EdgeS002G039082F02LogK = q11EdgeS002G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082F02LogArgument q11EdgeS002G039082F02LogK q11EdgeS002G039082F02LogDown q11EdgeS002G039082F02LogUp q11EdgeS002G039082F02LogY q11EdgeS002G039082F02LogH0 q11EdgeS002G039082F02LogP6 q11EdgeS002G039082F02LogPositive
    q11EdgeS002G039082F02LogDown_exact q11EdgeS002G039082F02LogUp_exact q11EdgeS002G039082F02LogY_exact q11EdgeS002G039082F02LogH0_exact q11EdgeS002G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02LogDown = N3.frac (821425214921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082F02LogUp = N3.frac (410712607461) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082F02LogY = N3.frac (-278086412855) (1920936842697) := rfl
  have hBridge7 : q11EdgeS002G039082F02LogH0 = N3.frac (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916) (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591) := rfl
  have hBridge8 : q11EdgeS002G039082F02LogP6 = N3.frac (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625) (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821425214921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821425214920 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1920936842697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1920936842696 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-278086412855 : Int) * 1 < (0 : Int) * 1920936842697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278086412854 rfl
  have hBridge16 : q11EdgeS002G039082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082F02LogY) = N3.frac (278086412855) (1920936842697) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-278086412855) (1920936842697))
  have hInt18 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-278086412855 : Int) * (17683250932066876638851813104597347784516229472021036950961460757581904174547733427429639796323457309614710968044939329644916 : Int) * (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) = (-4917471819313313015462100032170357354542999765404360752790279165426802475760328980804682993864343060522484075241241710617063051327795180 : Int) * 1920936842697 * 17559022381334453699238442931793044968773087684934444980446567887093036427324342550798409649491712529843826842711768278346591 := rfl
  have hBridge22 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0) = N3.frac (-4917471819313313015462100032170357354542999765404360752790279165426802475760328980804682993864343060522484075241241710617063051327795180) (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4917471819313313015462100032170357354542999765404360752790279165426802475760328980804682993864343060522484075241241710617063051327795180 : Int) * (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) = (-9834943638626626030924200064340714709085999530808721505580558330853604951520657961609365987728686121044968150482483421234126102655590360 : Int) * 1 * 33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) = N3.frac (-9834943638626626030924200064340714709085999530808721505580558330853604951520657961609365987728686121044968150482483421234126102655590360) (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4849200268448169058347872830938102470648099142307695686023300639759639096780617985153752495328184825354993581298732138204141448751682584301839472868927234564777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278086412855 : Int) * (213873629692509893345011734238358593115907348652529274874581889008321029053111954138428254827132948925118113383864604596136797910400390625 : Int) * (4849200268448169058347872830938102470648099142307695686023300639759639096780617985153752495328184825354993581298732138204141448751682584301839472868927234564777 : Int) = (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 1920936842697 * 2524393390071003107695293849163668993642541556157443005292499286174223470027644056474650397675778191032777423376049900401168248389536752491695068641 := rfl
  have hBridge32 : ((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) = N3.frac (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375) (4849200268448169058347872830938102470648099142307695686023300639759639096780617985153752495328184825354993581298732138204141448751682584301839472868927234564777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1920936842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-278086412855 : Int) * (-278086412855 : Int) * (3689998353630718922233809 : Int) = (77332053014561509251025 : Int) * 1920936842697 * 1920936842697 := rfl
  have hBridge37 : (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) = N3.frac (77332053014561509251025) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082F02LogY ^ 2) = (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogY) := pow_two q11EdgeS002G039082F02LogY
  have hBridge39 : (q11EdgeS002G039082F02LogY ^ 2) = N3.frac (77332053014561509251025) (3689998353630718922233809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3689998353630718922233809 - (77332053014561509251025 : Int) * 1) * (3689998353630718922233809 : Int) = (3612666300616157412982784 : Int) * 1 * 3689998353630718922233809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2)) = N3.frac (3612666300616157412982784) (3689998353630718922233809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4849200268448169058347872830938102470648099142307695686023300639759639096780617985153752495328184825354993581298732138204141448751682584301839472868927234564777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3689998353630718922233809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4747574582932920680917838446778130470755156410273642899927585969060876998941352500658886510162466272522508745024886583476065893255089219512987240355300168957952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3612666300616157412982784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 3689998353630718922233809 * (4747574582932920680917838446778130470755156410273642899927585969060876998941352500658886510162466272522508745024886583476065893255089219512987240355300168957952 : Int) = (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 4849200268448169058347872830938102470648099142307695686023300639759639096780617985153752495328184825354993581298732138204141448751682584301839472868927234564777 * (3612666300616157412982784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))) = N3.frac (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375) (4747574582932920680917838446778130470755156410273642899927585969060876998941352500658886510162466272522508745024886583476065893255089219512987240355300168957952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4747574582932920680917838446778130470755156410273642899927585969060876998941352500658886510162466272522508745024886583476065893255089219512987240355300168957952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * (2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 : Int) = (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 1 * 4747574582932920680917838446778130470755156410273642899927585969060876998941352500658886510162466272522508745024886583476065893255089219512987240355300168957952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2)))) = N3.frac (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375) (2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G039082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G039082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((410712607461 : Int) * 1099511627776 - (821425214921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821425214921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821425214921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821425214921 : Int) = (1 : Int) * 1099511627776 * (821425214921 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) / q11EdgeS002G039082F02LogDown) = N3.frac (1) (821425214921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9834943638626626030924200064340714709085999530808721505580558330853604951520657961609365987728686121044968150482483421234126102655590360 : Int) * 2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 - (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927) * (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) = (-53295554182168097348126518061474770452960802362386473105979561792980471994984221394847195272889766246252814516401927812489018605711723023863649839911700708840235 : Int) * 33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 * 2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) = N3.frac (-53295554182168097348126518061474770452960802362386473105979561792980471994984221394847195272889766246252814516401927812489018605711723023863649839911700708840235) (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53295554182168097348126518061474770452960802362386473105979561792980471994984221394847195272889766246252814516401927812489018605711723023863649839911700708840235 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) * (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Int) = (55330016481828618489233221892601557701454234586145635028799706293403823734086968386674718999714338214748290455828056460726473334254423531596568102033628684117201602787810910917 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogK : Rat) * L2.lo)) = N3.frac (55330016481828618489233221892601557701454234586145635028799706293403823734086968386674718999714338214748290455828056460726473334254423531596568102033628684117201602787810910917) (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9834943638626626030924200064340714709085999530808721505580558330853604951520657961609365987728686121044968150482483421234126102655590360 : Int) * 2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 + (59475350485468692901912950082227726702767171825315683872746757532273748215642140601074785492655239890764024158104073529142628121769304325697021484375 : Int) * 33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927) * (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) = (-53295554173008893373364339354580176140297732450160328644880946476577471335014064169638305620324249280383907573224268092140991282223758293111176973754359400246485 : Int) * 33729773014046563834600426598764947923338716015321905834161090018142367772199231479101988368623428697945755121734722182212979987013195927 * 2373787291466460340458919223389065235377578205136821449963792984530438499470676250329443255081233136261254372512443291738032946627544609756493620177650084478976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) = N3.frac (-53295554173008893373364339354580176140297732450160328644880946476577471335014064169638305620324249280383907573224268092140991282223758293111176973754359400246485) (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821425214921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53295554173008893373364339354580176140297732450160328644880946476577471335014064169638305620324249280383907573224268092140991282223758293111176973754359400246485 : Int) * 821425214921 + (1 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) * (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) = (-53295554172786375707577203343893530095416820119425916509841296141135377027854563088672775901746467396236487384351976435493503081683213522114557431389832700636373 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 * 821425214921 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) / q11EdgeS002G039082F02LogDown)) = N3.frac (-53295554172786375707577203343893530095416820119425916509841296141135377027854563088672775901746467396236487384351976435493503081683213522114557431389832700636373) (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53295554172786375707577203343893530095416820119425916509841296141135377027854563088672775901746467396236487384351976435493503081683213522114557431389832700636373 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152) * (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Int) = (55330016482723329186546837960945276000234739398764400546202224876780018804865406821773237199009335354335040751968367333229381893810030389761187079863893031475915901395484106043 : Int) * 182781621442917446215336780200958023124073521795535251647212059808843764459242071275367130641254951492116586683458133463828536890320934951250008753679056504881152 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) / q11EdgeS002G039082F02LogDown)) + ((q11EdgeS002G039082F02LogK : Rat) * L2.hi)) = N3.frac (55330016482723329186546837960945276000234739398764400546202224876780018804865406821773237199009335354335040751968367333229381893810030389761187079863893031475915901395484106043) (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490020788117 : Int) * 17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 ≤ (55330016481828618489233221892601557701454234586145635028799706293403823734086968386674718999714338214748290455828056460726473334254423531596568102033628684117201602787810910917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98653845755785637198917364418877615246365423236146342650310743532225932261861303550496572619940069500797792564454347934745765358257032243228075869222044782154194043998830592 rfl
  have hInt115 : (55330016481828618489233221892601557701454234586145635028799706293403823734086968386674718999714338214748290455828056460726473334254423531596568102033628684117201602787810910917 : Int) * 1099511627776 < ((3490020788117 : Int)+1) * 17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17332759942364240590307413144858277605173854169386157777147592299150780779625695847802112169259995337385931131562946380656079972625535744937444450841198230417845805956001169407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogK : Rat) * L2.lo))) = N3.frac (3490020788117) 1099511627776 := root129_rdn_cert (3490020788117 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490020788174 : Int)-1) * 17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 < (55330016482723329186546837960945276000234739398764400546202224876780018804865406821773237199009335354335040751968367333229381893810030389761187079863893031475915901395484106043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684296902928350570155379801448547529174807599289178644017556394192225285132537060207087587635263355127235557773803158317240246355229595100775780843931274231039370875128250367 rfl
  have hInt119 : (55330016482723329186546837960945276000234739398764400546202224876780018804865406821773237199009335354335040751968367333229381893810030389761187079863893031475915901395484106043 : Int) * 1099511627776 ≤ (3490020788174 : Int) * 17431413788120026227506330509277155220420219592622304119797903042683006711887557151352608741879935406886728924127400728590825737983792777180672526710420275200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9747116885191675657350950707828607691245411993333125475780346648490781426755020091145521154244672051759493366353597570273585491628563182079896745866489000968960629124871749632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) / q11EdgeS002G039082F02LogDown)) + ((q11EdgeS002G039082F02LogK : Rat) * L2.hi))) = N3.frac (3490020788174) 1099511627776 := root129_rup_cert (3490020788174 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082F02LogPositive.lo = N3.frac (3490020788117) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082F02LogPositive.hi = N3.frac (1745010394087) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490020788117 : Int) * 1099511627776 = (3490020788117 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogK : Rat) * L2.lo))) = q11EdgeS002G039082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490020788174 : Int) * 549755813888 = (1745010394087 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082F02LogY * q11EdgeS002G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F02LogY) * q11EdgeS002G039082F02LogP6) / ((1 : Rat) - (q11EdgeS002G039082F02LogY ^ 2))))) + ((q11EdgeS002G039082F02LogUp - q11EdgeS002G039082F02LogDown) / q11EdgeS002G039082F02LogDown)) + ((q11EdgeS002G039082F02LogK : Rat) * L2.hi))) = q11EdgeS002G039082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082F02LogValue : QI := ⟨((3490020788117 : Rat) / 1099511627776), ((1745010394087 : Rat) / 549755813888)⟩
theorem q11EdgeS002G039082F02LogValue_exact : logI q11EdgeS002G039082F02LogArgument = q11EdgeS002G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082F02LogArgument q11EdgeS002G039082F02LogK q11EdgeS002G039082F02LogPositive q11EdgeS002G039082F02LogValue q11EdgeS002G039082F02LogK_exact q11EdgeS002G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02LogArgument = N3.frac (37987892952469168785869699043852628342909961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (37987892952469168785869699043852628342909961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37987892952469168785869699043852628342909960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F02LogPositive.lo = N3.frac (3490020788117) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082F02LogPositive.hi = N3.frac (1745010394087) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G039082F02LogValue.lo = N3.frac (3490020788117) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082F02LogValue.hi = N3.frac (1745010394087) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3490020788117 : Int) * 1099511627776 = (3490020788117 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082F02LogPositive.lo = q11EdgeS002G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745010394087 : Int) * 549755813888 = (1745010394087 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G039082F02LogPositive.hi = q11EdgeS002G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082F02AtanMagnitude : Rat := ((6157813818701284150781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082F02AtanReduced : Rat := ((263100601825000000000 : Rat) / 6157813818701284150781)
def q11EdgeS002G039082F02AtanRatio : Rat := ((263100601825000000000 : Rat) / 6157813818701284150781)
def q11EdgeS002G039082F02AtanDown : Rat := ((46978063887 : Rat) / 1099511627776)
def q11EdgeS002G039082F02AtanUp : Rat := ((2936128993 : Rat) / 68719476736)
def q11EdgeS002G039082F02AtanIndex : Nat := 0
theorem q11EdgeS002G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082F02AtanArgument = q11EdgeS002G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082F02AtanArgument = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (6157813818701284150781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157813818701284150781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082F02AtanMagnitude = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6157813818701284150781 : Int) * 263100601825000000000 = (6157813818701284150781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082F02AtanArgument = q11EdgeS002G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082F02AtanMagnitude = q11EdgeS002G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G039082F02AtanMagnitude = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (6157813818701284150781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5894713216876284150780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (6157813818701284150781 : Int) = (263100601825000000000 : Int) * 1 * (6157813818701284150781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082F02AtanMagnitude) = N3.frac (263100601825000000000) (6157813818701284150781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082F02AtanReduced = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hInt14 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 6157813818701284150781 = (263100601825000000000 : Int) * 6157813818701284150781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082F02AtanMagnitude) = q11EdgeS002G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082F02AtanIndex_exact : atIdx q11EdgeS002G039082F02AtanReduced = q11EdgeS002G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G039082F02AtanReduced = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6157813818701284150781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6157813818701284150780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 6157813818701284150781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4053009004101284150780 rfl
  have hBridge13 : q11EdgeS002G039082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082F02AtanIndex]
theorem q11EdgeS002G039082F02AtanRatio_exact : (q11EdgeS002G039082F02AtanReduced - (q11EdgeS002G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082F02AtanReduced * ((q11EdgeS002G039082F02AtanIndex : Rat) / 4)) = q11EdgeS002G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G039082F02AtanReduced = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 6157813818701284150781) * (6157813818701284150781 : Int) = (263100601825000000000 : Int) * 6157813818701284150781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082F02AtanReduced - ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (6157813818701284150781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6157813818701284150781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082F02AtanReduced * ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082F02AtanReduced * ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (6157813818701284150781 : Int) = (263100601825000000000 : Int) * 6157813818701284150781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F02AtanReduced - ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F02AtanReduced * ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (6157813818701284150781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082F02AtanRatio = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hInt35 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6157813818701284150781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 6157813818701284150781 = (263100601825000000000 : Int) * 6157813818701284150781 := rfl
  have hBridge38 : ((q11EdgeS002G039082F02AtanReduced - ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F02AtanReduced * ((q11EdgeS002G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082F02AtanDown_exact : rdn q11EdgeS002G039082F02AtanRatio = q11EdgeS002G039082F02AtanDown := by
  have hBridge1 : q11EdgeS002G039082F02AtanRatio = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hInt2 : 0 < (6157813818701284150781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46978063887 : Int) * 6157813818701284150781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2250624086869641054253 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((46978063887 : Int)+1) * 6157813818701284150781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3907189731831643096527 rfl
  have hBridge5 : (rdn q11EdgeS002G039082F02AtanRatio) = N3.frac (46978063887) 1099511627776 := root129_rdn_cert (46978063887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46978063887 : Int) * 1099511627776 = (46978063887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082F02AtanRatio) = q11EdgeS002G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082F02AtanUp_exact : rup q11EdgeS002G039082F02AtanRatio = q11EdgeS002G039082F02AtanUp := by
  have hBridge1 : q11EdgeS002G039082F02AtanRatio = N3.frac (263100601825000000000) (6157813818701284150781) := rfl
  have hInt2 : 0 < (6157813818701284150781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46978063888 : Int)-1) * 6157813818701284150781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250624086869641054252 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (46978063888 : Int) * 6157813818701284150781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3907189731831643096528 rfl
  have hBridge5 : (rup q11EdgeS002G039082F02AtanRatio) = N3.frac (46978063888) 1099511627776 := root129_rup_cert (46978063888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F02AtanUp = N3.frac (2936128993) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46978063888 : Int) * 68719476736 = (2936128993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082F02AtanRatio) = q11EdgeS002G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082F02AtanH0 : Rat := ((993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G039082F02AtanH1 : Rat := ((821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G039082F02AtanH2 : Rat := ((135870076062773802560889601404277366291461108743781824784512659151257410557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G039082F02AtanH3 : Rat := ((16053725669266626940531107160828757048193672847431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G039082F02AtanH4 : Rat := ((13278321569381781439829015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F02AtanP1 : Rat := ((2206938486571053548769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082F02AtanP2 : Rat := ((4870577483508532305016470203029668661415361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082F02AtanP3 : Rat := ((10749064900181370809827071900808744419139701646978913801379240609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082F02AtanP4 : Rat := ((23722525022860307277641220535278849412102078436972200690227588755446745330575766760321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082F02AtanP5 : Rat := ((52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082F02AtanP6 : Rat := ((115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082F02AtanH6_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 6 0 = q11EdgeS002G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082F02AtanH5_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 5 1 = q11EdgeS002G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2206938486571053548769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH6)) = q11EdgeS002G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 5 0 q11EdgeS002G039082F02AtanH6 q11EdgeS002G039082F02AtanH5 q11EdgeS002G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d2bca91ef99bcfb : q11EdgeS002G039082F02AtanH4 = N3.frac (13278321569381781439829015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanH4_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 4 2 = q11EdgeS002G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH4 = N3.frac (13278321569381781439829015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2bca91ef99bcfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2206938486571053548769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2206938486571053548769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH5) = N3.frac (-2206938486571053548769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2206938486571053548769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278321569381781439829015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH5)) = N3.frac (13278321569381781439829015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278321569381781439829015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278321569381781439829015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH5)) = q11EdgeS002G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 4 1 q11EdgeS002G039082F02AtanH5 q11EdgeS002G039082F02AtanH4 q11EdgeS002G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b721e1d0f4df0f2f : q11EdgeS002G039082F02AtanH3 = N3.frac (16053725669266626940531107160828757048193672847431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanH3_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 3 3 = q11EdgeS002G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH3 = N3.frac (16053725669266626940531107160828757048193672847431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b721e1d0f4df0f2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH4 = N3.frac (13278321569381781439829015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2bca91ef99bcfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2206938486571053548769 : Int) * (13278321569381781439829015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3256048767615022815632285578622309717369303615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH4) = N3.frac (-3256048767615022815632285578622309717369303615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3256048767615022815632285578622309717369303615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16053725669266626940531107160828757048193672847431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH4)) = N3.frac (16053725669266626940531107160828757048193672847431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16053725669266626940531107160828757048193672847431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16053725669266626940531107160828757048193672847431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH4)) = q11EdgeS002G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 3 2 q11EdgeS002G039082F02AtanH4 q11EdgeS002G039082F02AtanH3 q11EdgeS002G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc6e9468c1480fc8 : q11EdgeS002G039082F02AtanH2 = N3.frac (135870076062773802560889601404277366291461108743781824784512659151257410557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanH2_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 2 4 = q11EdgeS002G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH2 = N3.frac (135870076062773802560889601404277366291461108743781824784512659151257410557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6e9468c1480fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH3 = N3.frac (16053725669266626940531107160828757048193672847431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b721e1d0f4df0f2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2206938486571053548769 : Int) * (16053725669266626940531107160828757048193672847431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-35429585032358163404861230585471885451030263128166998170203669654862439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH3) = N3.frac (-35429585032358163404861230585471885451030263128166998170203669654862439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-35429585032358163404861230585471885451030263128166998170203669654862439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135870076062773802560889601404277366291461108743781824784512659151257410557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH3)) = N3.frac (135870076062773802560889601404277366291461108743781824784512659151257410557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135870076062773802560889601404277366291461108743781824784512659151257410557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135870076062773802560889601404277366291461108743781824784512659151257410557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH3)) = q11EdgeS002G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 2 3 q11EdgeS002G039082F02AtanH3 q11EdgeS002G039082F02AtanH2 q11EdgeS002G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_021bb8ef50d4f293 : q11EdgeS002G039082F02AtanH1 = N3.frac (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanH1_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 1 5 = q11EdgeS002G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH1 = N3.frac (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_021bb8ef50d4f293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH2 = N3.frac (135870076062773802560889601404277366291461108743781824784512659151257410557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6e9468c1480fc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2206938486571053548769 : Int) * (135870076062773802560889601404277366291461108743781824784512659151257410557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-299856900036271945891353558902419911774887089935606985234533670840188587369476444549184454954333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH2) = N3.frac (-299856900036271945891353558902419911774887089935606985234533670840188587369476444549184454954333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-299856900036271945891353558902419911774887089935606985234533670840188587369476444549184454954333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH2)) = N3.frac (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH2)) = q11EdgeS002G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 1 4 q11EdgeS002G039082F02AtanH2 q11EdgeS002G039082F02AtanH1 q11EdgeS002G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c5073f45d3b31b7 : q11EdgeS002G039082F02AtanH0 = N3.frac (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanH0_exact : hsum (-q11EdgeS002G039082F02AtanDown ^ 2) 0 6 = q11EdgeS002G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge8 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (-2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F02AtanH0 = N3.frac (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c5073f45d3b31b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F02AtanH1 = N3.frac (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_021bb8ef50d4f293
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2206938486571053548769 : Int) * (821455438129441565884409296198570304386716579837504495473907417999034028663438182425192850105718761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-604300540470317161512606274845102184523755560280618442773132115028107679390757037652764718955033828755070673763503918403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH1) = N3.frac (-604300540470317161512606274845102184523755560280618442773132115028107679390757037652764718955033828755070673763503918403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-604300540470317161512606274845102184523755560280618442773132115028107679390757037652764718955033828755070673763503918403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH1)) = N3.frac (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F02AtanDown ^ 2)) * q11EdgeS002G039082F02AtanH1)) = q11EdgeS002G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F02AtanDown ^ 2) 0 5 q11EdgeS002G039082F02AtanH1 q11EdgeS002G039082F02AtanH0 q11EdgeS002G039082F02AtanH1_exact hBridge33
theorem q11EdgeS002G039082F02AtanP0_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e6aee4b6bafa0df4 : q11EdgeS002G039082F02AtanP1 = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP1_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP1 = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6aee4b6bafa0df4
  have hBridge2 : q11EdgeS002G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP0 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2206938486571053548769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2206938486571053548769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP0 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 0 q11EdgeS002G039082F02AtanP0 q11EdgeS002G039082F02AtanP1 q11EdgeS002G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08f983520c817d52 : q11EdgeS002G039082F02AtanP2 = N3.frac (4870577483508532305016470203029668661415361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP2_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP2 = N3.frac (4870577483508532305016470203029668661415361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08f983520c817d52
  have hBridge2 : q11EdgeS002G039082F02AtanP1 = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6aee4b6bafa0df4
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2206938486571053548769 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4870577483508532305016470203029668661415361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP1 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (4870577483508532305016470203029668661415361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4870577483508532305016470203029668661415361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4870577483508532305016470203029668661415361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP1 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 1 q11EdgeS002G039082F02AtanP1 q11EdgeS002G039082F02AtanP2 q11EdgeS002G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd238dd0d29dac2d : q11EdgeS002G039082F02AtanP3 = N3.frac (10749064900181370809827071900808744419139701646978913801379240609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP3_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP3 = N3.frac (10749064900181370809827071900808744419139701646978913801379240609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd238dd0d29dac2d
  have hBridge2 : q11EdgeS002G039082F02AtanP2 = N3.frac (4870577483508532305016470203029668661415361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08f983520c817d52
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4870577483508532305016470203029668661415361 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10749064900181370809827071900808744419139701646978913801379240609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP2 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (10749064900181370809827071900808744419139701646978913801379240609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10749064900181370809827071900808744419139701646978913801379240609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10749064900181370809827071900808744419139701646978913801379240609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP2 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 2 q11EdgeS002G039082F02AtanP2 q11EdgeS002G039082F02AtanP3 q11EdgeS002G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0591b8c4b948e7bc : q11EdgeS002G039082F02AtanP4 = N3.frac (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP4_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP4 = N3.frac (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0591b8c4b948e7bc
  have hBridge2 : q11EdgeS002G039082F02AtanP3 = N3.frac (10749064900181370809827071900808744419139701646978913801379240609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd238dd0d29dac2d
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10749064900181370809827071900808744419139701646978913801379240609 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP3 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP3 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 3 q11EdgeS002G039082F02AtanP3 q11EdgeS002G039082F02AtanP4 q11EdgeS002G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_276eb1a5d4c78ee0 : q11EdgeS002G039082F02AtanP5 = N3.frac (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP5_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP5 = N3.frac (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_276eb1a5d4c78ee0
  have hBridge2 : q11EdgeS002G039082F02AtanP4 = N3.frac (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0591b8c4b948e7bc
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23722525022860307277641220535278849412102078436972200690227588755446745330575766760321 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP4 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP4 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 4 q11EdgeS002G039082F02AtanP4 q11EdgeS002G039082F02AtanP5 q11EdgeS002G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bd3de1b6c91cc5e : q11EdgeS002G039082F02AtanP6 = N3.frac (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanP6_exact : (q11EdgeS002G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G039082F02AtanP6 = N3.frac (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bd3de1b6c91cc5e
  have hBridge2 : q11EdgeS002G039082F02AtanP5 = N3.frac (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_276eb1a5d4c78ee0
  have hBridge3 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46978063887 : Int) * (46978063887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2206938486571053548769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F02AtanDown ^ 2) = (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanDown) := pow_two q11EdgeS002G039082F02AtanDown
  have hBridge10 : (q11EdgeS002G039082F02AtanDown ^ 2) = N3.frac (2206938486571053548769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52354153471595274032878078221167229863594095780912716242892797622930400210556236201328224264520537307594849 : Int) * (2206938486571053548769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F02AtanP5 * (q11EdgeS002G039082F02AtanDown ^ 2)) = N3.frac (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F02AtanP5 * (q11EdgeS002G039082F02AtanDown ^ 2)) = q11EdgeS002G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F02AtanDown ^ 2) 5 q11EdgeS002G039082F02AtanP5 q11EdgeS002G039082F02AtanP6 q11EdgeS002G039082F02AtanP5_exact hBridge19
def q11EdgeS002G039082F02AtanSeries : QI := ⟨((733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Rat) / (5005 * 2 ^ 520)), ((733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G039082F02AtanShifted : QI := ⟨((733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Rat) / (5005 * 2 ^ 520)), ((733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G039082F02AtanPositive : QI := ⟨((500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G039082F02AtanValue : QI := ⟨((840079658873 : Rat) / 549755813888), ((420039829437 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_93c34b5e59b9bde8 : q11EdgeS002G039082F02AtanSeries.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e95b913f765a05b : q11EdgeS002G039082F02AtanSeries.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanSeries_exact : atser q11EdgeS002G039082F02AtanRatio = q11EdgeS002G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082F02AtanRatio q11EdgeS002G039082F02AtanDown q11EdgeS002G039082F02AtanUp q11EdgeS002G039082F02AtanH0 q11EdgeS002G039082F02AtanP6 q11EdgeS002G039082F02AtanSeries
    q11EdgeS002G039082F02AtanDown_exact q11EdgeS002G039082F02AtanUp_exact q11EdgeS002G039082F02AtanH0_exact q11EdgeS002G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02AtanDown = N3.frac (46978063887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082F02AtanUp = N3.frac (2936128993) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G039082F02AtanH0 = N3.frac (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c5073f45d3b31b7
  have hBridge7 : q11EdgeS002G039082F02AtanP6 = N3.frac (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bd3de1b6c91cc5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46978063887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46978063887 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (46978063887 : Int) * (993561902522989489856016274946314469432412974678970433997030720153121226797093102894760696293898031274067650535744281031357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (46675614532414266740685470995739718640188405353036386363696625939654947414929656173677132628071345841456674093228184611385971396304659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) = N3.frac (46675614532414266740685470995739718640188405353036386363696625939654947414929656173677132628071345841456674093228184611385971396304659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46978063887 : Int) * (115542396228311143211626402648176440378876657728281061875883335990597456981063993709349265945621688539145440161243313057514690881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) = N3.frac (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat)) = N3.frac (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((46675614532414266740685470995739718640188405353036386363696625939654947414929656173677132628071345841456674093228184611385971396304659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) - ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat))) = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((46675614532414266740685470995739718640188405353036386363696625939654947414929656173677132628071345841456674093228184611385971396304659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5427958071670668723909791504782018800167114112052220011497447422724973765356158445713175924789969152124790188279623942167466453648674314447 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (733555622210000382864241109866147147991397006050568332224838871557590800419872229196852824955252104526944354638102570809062094041478904828823924008360174423887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) + ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat))) = N3.frac (733555622210000382864241109866147147991397006050568332224838871557590800419872229196852824955252104526944354638102570809062094041478904828823924008360174423887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2936128993 : Int) * 1099511627776 - (46978063887 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G039082F02AtanUp - q11EdgeS002G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((733555622210000382864241109866147147991397006050568332224838871557590800419872229196852824955252104526944354638102570809062094041478904828823924008360174423887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) + ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F02AtanUp - q11EdgeS002G039082F02AtanDown)) = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082F02AtanSeries.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c34b5e59b9bde8
  have hBridge52 : q11EdgeS002G039082F02AtanSeries.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e95b913f765a05b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) - ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat))) = q11EdgeS002G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanH0) + ((q11EdgeS002G039082F02AtanDown * q11EdgeS002G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F02AtanUp - q11EdgeS002G039082F02AtanDown)) = q11EdgeS002G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eada90fe7618e481 : q11EdgeS002G039082F02AtanShifted.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5002546930477d6 : q11EdgeS002G039082F02AtanShifted.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanShifted_exact : atanS q11EdgeS002G039082F02AtanReduced = q11EdgeS002G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082F02AtanReduced q11EdgeS002G039082F02AtanRatio q11EdgeS002G039082F02AtanIndex q11EdgeS002G039082F02AtanSeries q11EdgeS002G039082F02AtanShifted
    q11EdgeS002G039082F02AtanIndex_exact q11EdgeS002G039082F02AtanRatio_exact q11EdgeS002G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02AtanSeries.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c34b5e59b9bde8
  have hBridge5 : q11EdgeS002G039082F02AtanSeries.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e95b913f765a05b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082F02AtanSeries.lo) = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082F02AtanSeries.hi) = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082F02AtanShifted.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eada90fe7618e481
  have hBridge17 : q11EdgeS002G039082F02AtanShifted.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5002546930477d6
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082F02AtanSeries.lo) = q11EdgeS002G039082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082F02AtanSeries.hi) = q11EdgeS002G039082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_49f6edfa6b240109 : q11EdgeS002G039082F02AtanPositive.lo = N3.frac (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66afc9e1f6033305 : q11EdgeS002G039082F02AtanPositive.hi = N3.frac (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F02AtanPositive_exact : atanP q11EdgeS002G039082F02AtanMagnitude = q11EdgeS002G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082F02AtanMagnitude q11EdgeS002G039082F02AtanReduced q11EdgeS002G039082F02AtanShifted q11EdgeS002G039082F02AtanPositive
    q11EdgeS002G039082F02AtanReduced_exact q11EdgeS002G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02AtanMagnitude = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (6157813818701284150781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5894713216876284150780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082F02AtanShifted.lo = N3.frac (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eada90fe7618e481
  have hBridge24 : q11EdgeS002G039082F02AtanShifted.hi = N3.frac (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5002546930477d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (733555622225624734358572650984212042126511803410840065928877052167640881002797214749645751883954236572777131953757504599324734189070621947098761876318156754767 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F02AtanShifted.hi) = N3.frac (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (733555622210000378684713394679732230580857547368413856096161005277381391566837713698623025631010101327798892549826323672973649066168469359874754698880952299697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F02AtanShifted.lo) = N3.frac (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082F02AtanPositive.lo = N3.frac (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f6edfa6b240109
  have hBridge46 : q11EdgeS002G039082F02AtanPositive.hi = N3.frac (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66afc9e1f6033305
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F02AtanShifted.hi) = q11EdgeS002G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F02AtanShifted.lo) = q11EdgeS002G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082F02AtanValue_exact : atanI q11EdgeS002G039082F02AtanArgument = q11EdgeS002G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082F02AtanArgument q11EdgeS002G039082F02AtanMagnitude q11EdgeS002G039082F02AtanPositive q11EdgeS002G039082F02AtanValue
    q11EdgeS002G039082F02AtanMagnitude_exact q11EdgeS002G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02AtanArgument = N3.frac (6157813818701284150781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (6157813818701284150781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157813818701284150781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F02AtanPositive.lo = N3.frac (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f6edfa6b240109
  have hBridge10 : q11EdgeS002G039082F02AtanPositive.hi = N3.frac (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66afc9e1f6033305
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1680159317746 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310654103474142225819605580055943354390396907670846447756224414855527709399273939658981173610134756907033856312248771073226204747985545589442479806108563448901416527748661248 rfl
  have hInt13 : (500705714167682473244574232441516393332150275320089716657590863842904608242540576231448712105640798495758781872625203708752700997664991631427560575645484979224915890016656173 : Int) * 1099511627776 < ((1680159317746 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17012296376261575368714708596499320746488961138064337671053051090895283620833983284834162631688249223769900768919992034796442632257582255195705805587974151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G039082F02AtanPositive.lo) = N3.frac (1680159317746) 1099511627776 := root129_rdn_cert (1680159317746 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1680159317748 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310654192926556378740905580506759441409840283184363620177049056698660643134489908084172571816821688716558837854498649259510274801095018475192093763480641727319828135344603135 rfl
  have hInt17 : (500705714167980484180543681237347388235797989740235364516473765150645822963667279972218705607975532584602351950668333268183862977706267739662223509992326008597604803914982611 : Int) * 1099511627776 ≤ (1680159317748 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17012206923847422447414708145683233727045585624547165250228409247762349885618014859642764425001317414244919226670113848512372579148109369446091848215895872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G039082F02AtanPositive.hi) = N3.frac (1680159317748) 1099511627776 := root129_rup_cert (1680159317748 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082F02AtanValue.lo = N3.frac (840079658873) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082F02AtanValue.hi = N3.frac (420039829437) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680159317746 : Int) * 549755813888 = (840079658873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082F02AtanPositive.lo) = q11EdgeS002G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680159317748 : Int) * 274877906944 = (420039829437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082F02AtanPositive.hi) = q11EdgeS002G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082F02 : EV := ⟨⟨((3503928614239 : Rat) / 1099511627776), ((3503928614379 : Rat) / 1099511627776)⟩, ⟨((3490020788117 : Rat) / 2199023255552), ((1745010394087 : Rat) / 1099511627776)⟩, ⟨((840079658873 : Rat) / 549755813888), ((420039829437 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G039082F02AtU_exact : edge q11EdgeS002G039082F02U q11EdgeS002G039082Y = q11EdgeS002G039082F02 := by
  refine q11Edge082_exact q11EdgeS002G039082F02U q11EdgeS002G039082Y q11EdgeS002G039082F02LogArgument q11EdgeS002G039082F02AtanArgument q11EdgeS002G039082F02LogValue q11EdgeS002G039082F02AtanValue q11EdgeS002G039082F02
    q11EdgeS002G039082F02LogArgument_exact q11EdgeS002G039082F02AtanArgument_exact q11EdgeS002G039082F02LogValue_exact q11EdgeS002G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F02U = N3.frac (6157813818701284150781) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (6157813818701284150781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157813818701284150781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082F02LogValue.lo = N3.frac (3490020788117) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082F02LogValue.hi = N3.frac (1745010394087) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3490020788117 : Int) * (2199023255552 : Int) = (3490020788117 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) = N3.frac (3490020788117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745010394087 : Int) * (1099511627776 : Int) = (1745010394087 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) = N3.frac (1745010394087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082F02AtanValue.lo = N3.frac (840079658873) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082F02AtanValue.hi = N3.frac (420039829437) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3490020788117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290997532565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (1290997532565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6157813818701284150781 : Int) * (1290997532565 : Int) * (554400138033303853421861797888000 : Int) = (1589944489187603618291042483536653 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (1589944489187603618291042483536653) (554400138033303853421861797888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (840079658873 : Int) * (2165625539192593177429147648 : Int) = (690704574470084378885078125 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.lo) = N3.frac (690704574470084378885078125) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1589944489187603618291042483536653 : Int) * 2165625539192593177429147648 + (690704574470084378885078125 : Int) * 554400138033303853421861797888000) * (554400138033303853421861797888000 : Int) = (1766764860251945219285622483536653 : Int) * 554400138033303853421861797888000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.lo)) = N3.frac (1766764860251945219285622483536653) (554400138033303853421861797888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745010394087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645498766311 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (645498766311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6157813818701284150781 : Int) * (645498766311 : Int) * (1386000345083259633554654494720000 : Int) = (3974861223144506739560592807138891 : Int) * 1260559970508674845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (3974861223144506739560592807138891) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (63694868799782152277327872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (420039829437 : Int) * (63694868799782152277327872 : Int) = (20314840425614899066640625 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.hi) = N3.frac (20314840425614899066640625) (63694868799782152277327872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (63694868799782152277327872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3974861223144506739560592807138891 : Int) * 63694868799782152277327872 + (20314840425614899066640625 : Int) * 1386000345083259633554654494720000) * (1386000345083259633554654494720000 : Int) = (4416912150805886943250692807138891 : Int) * 1386000345083259633554654494720000 * 63694868799782152277327872 := rfl
  have hBridge77 : ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.hi)) = N3.frac (4416912150805886943250692807138891) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554400138033303853421861797888000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3503928614239 : Int) * 554400138033303853421861797888000 ≤ (1766764860251945219285622483536653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108759575833057005736164461641728 rfl
  have hInt80 : (1766764860251945219285622483536653 : Int) * 1099511627776 < ((3503928614239 : Int)+1) * 554400138033303853421861797888000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445640562200246847685697336246271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.lo))) = N3.frac (3503928614239) 1099511627776 := root129_rdn_cert (3503928614239 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386000345083259633554654494720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3503928614379 : Int)-1) * 1386000345083259633554654494720000 < (4416912150805886943250692807138891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158170332213626800237559641276415 rfl
  have hInt84 : (4416912150805886943250692807138891 : Int) * 1099511627776 ≤ (3503928614379 : Int) * 1386000345083259633554654494720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227830012869632833317094853443584 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.hi))) = N3.frac (3503928614379) 1099511627776 := root129_rup_cert (3503928614379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082F02.g.lo = N3.frac (3503928614239) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3503928614239 : Int) * 1099511627776 = (3503928614239 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.lo))) = q11EdgeS002G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082F02.g.hi = N3.frac (3503928614379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3503928614379 : Int) * 1099511627776 = (3503928614379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F02AtanValue.hi))) = q11EdgeS002G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082F02.l.lo = N3.frac (3490020788117) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3490020788117 : Int) * 2199023255552 = (3490020788117 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.lo) = q11EdgeS002G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082F02.l.hi = N3.frac (1745010394087) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745010394087 : Int) * 1099511627776 = (1745010394087 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F02LogValue.hi) = q11EdgeS002G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082F02.a.lo = N3.frac (840079658873) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840079658873 : Int) * 549755813888 = (840079658873 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082F02AtanValue.lo = q11EdgeS002G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082F02.a.hi = N3.frac (420039829437) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420039829437 : Int) * 274877906944 = (420039829437 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G039082F02AtanValue.hi = q11EdgeS002G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082F02_exact : edge (q11EdgeS002G039082X + frequencyEdge 2) q11EdgeS002G039082Y = q11EdgeS002G039082F02 := by
  rw [q11EdgeS002G039082F02U_exact]
  exact q11EdgeS002G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
