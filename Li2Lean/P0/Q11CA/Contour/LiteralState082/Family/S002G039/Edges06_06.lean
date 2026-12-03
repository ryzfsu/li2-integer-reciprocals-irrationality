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
def q11EdgeS002G039082P06U : Rat := ((1745853921920922193281 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082P06LogArgument : Rat := ((3117227843367342679329830095679487521544961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082P06AtanArgument : Rat := ((1745853921920922193281 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082P06U_exact : q11EdgeS002G039082X - pinnedEdge 6 = q11EdgeS002G039082P06U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (32 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (1745853921920922193281 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 6) = N3.frac (1745853921920922193281) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P06U = N3.frac (1745853921920922193281) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1745853921920922193281 : Int) * 1260559970508674845000 = (1745853921920922193281 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 6) = q11EdgeS002G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P06LogArgument_exact : q11EdgeS002G039082P06U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P06LogArgument := by
  have hBridge1 : q11EdgeS002G039082P06U = N3.frac (1745853921920922193281) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1745853921920922193281 : Int) * (1745853921920922193281 : Int) * (1589011439248831194964659397935774025000000 : Int) = (3048005916686665485999205095679487521544961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082P06U * q11EdgeS002G039082P06U) = N3.frac (3048005916686665485999205095679487521544961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06U ^ 2) = (q11EdgeS002G039082P06U * q11EdgeS002G039082P06U) := pow_two q11EdgeS002G039082P06U
  have hBridge8 : (q11EdgeS002G039082P06U ^ 2) = N3.frac (3048005916686665485999205095679487521544961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3048005916686665485999205095679487521544961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P06U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P06LogArgument = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 = (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P06U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P06AtanArgument_exact : q11EdgeS002G039082P06U / q11EdgeS002G039082Y = q11EdgeS002G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P06U = N3.frac (1745853921920922193281) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1745853921920922193281 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (1745853921920922193281 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P06U / q11EdgeS002G039082Y) = N3.frac (1745853921920922193281) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P06AtanArgument = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1745853921920922193281 : Int) * 263100601825000000000 = (1745853921920922193281 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P06U / q11EdgeS002G039082Y) = q11EdgeS002G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P06LogK : Int := 1
def q11EdgeS002G039082P06LogDown : Rat := ((1078478158039 : Rat) / 1099511627776)
def q11EdgeS002G039082P06LogUp : Rat := ((134809769755 : Rat) / 137438953472)
def q11EdgeS002G039082P06LogY : Rat := ((-21033469737 : Rat) / 2177989785815)
theorem q11EdgeS002G039082P06LogK_exact : logRed q11EdgeS002G039082P06LogArgument = q11EdgeS002G039082P06LogK := by
  have hBridge1 : q11EdgeS002G039082P06LogArgument = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (161202182111114496543936106970755259880641 : Int) * 3117227843367342679329830095679487521544961 + (-316236823773834068117570908369993638696271 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P06LogArgument.num = (3117227843367342679329830095679487521544961 : Int) ∧ q11EdgeS002G039082P06LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (161202182111114496543936106970755259880641) (-316236823773834068117570908369993638696271) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3117227843367342679329830095679487521544961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3117227843367342679329830095679487521544961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3117227843367342679329830095679487521544961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3178022878497662389929318795871548050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3117227843367342679329830095679487521544961 : Int) * 1 * (3178022878497662389929318795871548050000000 : Int) = (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P06LogArgument / pow2z (1 : Int)) = N3.frac (3117227843367342679329830095679487521544961) (3178022878497662389929318795871548050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3178022878497662389929318795871548050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3178022878497662389929318795871548049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3117227843367342679329830095679487521544961 : Int) * 3 ≤ (4 : Int) * 3178022878497662389929318795871548050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3360407983888621521727784896447729635365117 rfl
  have hBridge42 : (q11EdgeS002G039082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3178022878497662389929318795871548050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3178022878497662389929318795871548049999999 rfl
  have hInt45 : (2 : Int) * 3178022878497662389929318795871548050000000 ≤ (3117227843367342679329830095679487521544961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2995637773106703258130852695295366464634883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3117227843367342679329830095679487521544961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G039082P06LogDown_exact : rdn (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK) = q11EdgeS002G039082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogArgument = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3178022878497662389929318795871548050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3117227843367342679329830095679487521544961 : Int) * 1 * (3178022878497662389929318795871548050000000 : Int) = (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK) = N3.frac (3117227843367342679329830095679487521544961) (3178022878497662389929318795871548050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3178022878497662389929318795871548050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078478158039 : Int) * 3178022878497662389929318795871548050000000 ≤ (3117227843367342679329830095679487521544961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537280611280358920498570975897665530436736 rfl
  have hInt18 : (3117227843367342679329830095679487521544961 : Int) * 1099511627776 < ((1078478158039 : Int)+1) * 3178022878497662389929318795871548050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1640742267217303469430747819973882519563263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK)) = N3.frac (1078478158039) 1099511627776 := root129_rdn_cert (1078478158039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P06LogDown = N3.frac (1078478158039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078478158039 : Int) * 1099511627776 = (1078478158039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK)) = q11EdgeS002G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P06LogUp_exact : rup (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK) = q11EdgeS002G039082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogArgument = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3178022878497662389929318795871548050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3117227843367342679329830095679487521544961 : Int) * 1 * (3178022878497662389929318795871548050000000 : Int) = (3117227843367342679329830095679487521544961 : Int) * 1589011439248831194964659397935774025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK) = N3.frac (3117227843367342679329830095679487521544961) (3178022878497662389929318795871548050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3178022878497662389929318795871548050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078478158040 : Int)-1) * 3178022878497662389929318795871548050000000 < (3117227843367342679329830095679487521544961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537280611280358920498570975897665530436735 rfl
  have hInt18 : (3117227843367342679329830095679487521544961 : Int) * 1099511627776 ≤ (1078478158040 : Int) * 3178022878497662389929318795871548050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1640742267217303469430747819973882519563264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK)) = N3.frac (1078478158040) 1099511627776 := root129_rup_cert (1078478158040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P06LogUp = N3.frac (134809769755) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078478158040 : Int) * 137438953472 = (134809769755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P06LogArgument / pow2z q11EdgeS002G039082P06LogK)) = q11EdgeS002G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P06LogY_exact : logCoordinate q11EdgeS002G039082P06LogDown = q11EdgeS002G039082P06LogY := by
  have hBridge1 : q11EdgeS002G039082P06LogDown = N3.frac (1078478158039) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1078478158039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21033469737 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P06LogDown - (1 : Rat)) = N3.frac (-21033469737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1078478158039 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2177989785815 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P06LogDown + (1 : Rat)) = N3.frac (2177989785815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21033469737 : Int) * 1099511627776 * (2177989785815 : Int) = (-21033469737 : Int) * 1099511627776 * (2177989785815 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P06LogDown - (1 : Rat)) / (q11EdgeS002G039082P06LogDown + (1 : Rat))) = N3.frac (-21033469737) (2177989785815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P06LogDown = ((q11EdgeS002G039082P06LogDown - (1 : Rat)) / (q11EdgeS002G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P06LogDown = N3.frac (-21033469737) (2177989785815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt23 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21033469737 : Int) * 2177989785815 = (-21033469737 : Int) * 2177989785815 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P06LogDown = q11EdgeS002G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P06LogH0 : Rat := ((26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124 : Rat) / 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875)
def q11EdgeS002G039082P06LogH1 : Rat := ((5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963 : Rat) / 16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625)
def q11EdgeS002G039082P06LogH2 : Rat := ((234847880676523994099274305999141660165207557387412238596993104930602071584 : Rat) / 1174161179142988088296152270172361704776488636931584600604142995411314046875)
def q11EdgeS002G039082P06LogH3 : Rat := ((247541229726186484331644559996604314167144990639127 : Rat) / 1732662914556205004271707630392638383813007460998125)
def q11EdgeS002G039082P06LogH4 : Rat := ((52184016239901760980998996 : Rat) / 469620311204332487946208275)
def q11EdgeS002G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P06LogP1 : Rat := ((442406849177294849169 : Rat) / 4743639507114469575214225)
def q11EdgeS002G039082P06LogP2 : Rat := ((195723820198981712161008580503858459990561 : Rat) / 22502115773457207847684514680423875114454642350625)
def q11EdgeS002G039082P06LogP3 : Rat := ((86589558603174877466735724987650242949763041438840133658693809 : Rat) / 106741925376635280754195660924760154979680785175598600054922090491937640625)
def q11EdgeS002G039082P06LogP4 : Rat := ((38307813793283321668179830632511875073958446671118133822871427730819759992209094721 : Rat) / 506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625)
def q11EdgeS002G039082P06LogP5 : Rat := ((16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849 : Rat) / 2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625)
def q11EdgeS002G039082P06LogP6 : Rat := ((7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481 : Rat) / 11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625)
theorem q11EdgeS002G039082P06LogH6_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 6 0 = q11EdgeS002G039082P06LogH6 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P06LogH5_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 5 1 = q11EdgeS002G039082P06LogH5 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4743639507114469575214225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH6)) = q11EdgeS002G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 5 0 q11EdgeS002G039082P06LogH6 q11EdgeS002G039082P06LogH5 q11EdgeS002G039082P06LogH6_exact hBridge32
theorem q11EdgeS002G039082P06LogH4_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 4 2 = q11EdgeS002G039082P06LogH4 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH4 = N3.frac (52184016239901760980998996) (469620311204332487946208275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52180034578259165327356475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (1 : Int) * (52180034578259165327356475 : Int) = (442406849177294849169 : Int) * 4743639507114469575214225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH5) = N3.frac (442406849177294849169) (52180034578259165327356475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52180034578259165327356475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469620311204332487946208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52180034578259165327356475 + (442406849177294849169 : Int) * 9) * (469620311204332487946208275 : Int) = (52184016239901760980998996 : Int) * 9 * 52180034578259165327356475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH5)) = N3.frac (52184016239901760980998996) (469620311204332487946208275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469620311204332487946208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469620311204332487946208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52184016239901760980998996 : Int) * 469620311204332487946208275 = (52184016239901760980998996 : Int) * 469620311204332487946208275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH5)) = q11EdgeS002G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 4 1 q11EdgeS002G039082P06LogH5 q11EdgeS002G039082P06LogH4 q11EdgeS002G039082P06LogH5_exact hBridge32
theorem q11EdgeS002G039082P06LogH3_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 3 3 = q11EdgeS002G039082P06LogH3 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH3 = N3.frac (247541229726186484331644559996604314167144990639127) (1732662914556205004271707630392638383813007460998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH4 = N3.frac (52184016239901760980998996) (469620311204332487946208275) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469620311204332487946208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247523273508029286324529661484662626259001065856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (52184016239901760980998996 : Int) * (247523273508029286324529661484662626259001065856875 : Int) = (2565174022456858159271215991669701163417826036 : Int) * 4743639507114469575214225 * 469620311204332487946208275 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH4) = N3.frac (2565174022456858159271215991669701163417826036) (247523273508029286324529661484662626259001065856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247523273508029286324529661484662626259001065856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1732662914556205004271707630392638383813007460998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247523273508029286324529661484662626259001065856875 + (2565174022456858159271215991669701163417826036 : Int) * 7) * (1732662914556205004271707630392638383813007460998125 : Int) = (247541229726186484331644559996604314167144990639127 : Int) * 7 * 247523273508029286324529661484662626259001065856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH4)) = N3.frac (247541229726186484331644559996604314167144990639127) (1732662914556205004271707630392638383813007460998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1732662914556205004271707630392638383813007460998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1732662914556205004271707630392638383813007460998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247541229726186484331644559996604314167144990639127 : Int) * 1732662914556205004271707630392638383813007460998125 = (247541229726186484331644559996604314167144990639127 : Int) * 1732662914556205004271707630392638383813007460998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH4)) = q11EdgeS002G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 3 2 q11EdgeS002G039082P06LogH4 q11EdgeS002G039082P06LogH3 q11EdgeS002G039082P06LogH4_exact hBridge32
theorem q11EdgeS002G039082P06LogH2_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 2 4 = q11EdgeS002G039082P06LogH2 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH2 = N3.frac (234847880676523994099274305999141660165207557387412238596993104930602071584) (1174161179142988088296152270172361704776488636931584600604142995411314046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH3 = N3.frac (247541229726186484331644559996604314167144990639127) (1732662914556205004271707630392638383813007460998125) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1732662914556205004271707630392638383813007460998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (247541229726186484331644559996604314167144990639127 : Int) * (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) = (15644847926376440043851964669319209909830001095318476164505848339262209 : Int) * 4743639507114469575214225 * 1732662914556205004271707630392638383813007460998125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH3) = N3.frac (15644847926376440043851964669319209909830001095318476164505848339262209) (1174161179142988088296152270172361704776488636931584600604142995411314046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1174161179142988088296152270172361704776488636931584600604142995411314046875 + (15644847926376440043851964669319209909830001095318476164505848339262209 : Int) * 5) * (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) = (234847880676523994099274305999141660165207557387412238596993104930602071584 : Int) * 5 * 1174161179142988088296152270172361704776488636931584600604142995411314046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH3)) = N3.frac (234847880676523994099274305999141660165207557387412238596993104930602071584) (1174161179142988088296152270172361704776488636931584600604142995411314046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234847880676523994099274305999141660165207557387412238596993104930602071584 : Int) * 1174161179142988088296152270172361704776488636931584600604142995411314046875 = (234847880676523994099274305999141660165207557387412238596993104930602071584 : Int) * 1174161179142988088296152270172361704776488636931584600604142995411314046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH3)) = q11EdgeS002G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 2 3 q11EdgeS002G039082P06LogH3 q11EdgeS002G039082P06LogH2 q11EdgeS002G039082P06LogH3_exact hBridge32
theorem q11EdgeS002G039082P06LogH1_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 1 5 = q11EdgeS002G039082P06LogH1 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH1 = N3.frac (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963) (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH2 = N3.frac (234847880676523994099274305999141660165207557387412238596993104930602071584) (1174161179142988088296152270172361704776488636931584600604142995411314046875) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1174161179142988088296152270172361704776488636931584600604142995411314046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (234847880676523994099274305999141660165207557387412238596993104930602071584 : Int) * (5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875 : Int) = (103898310926066288084558170116782342672793267377206450250312064968352558877953963309844220913696 : Int) * 4743639507114469575214225 * 1174161179142988088296152270172361704776488636931584600604142995411314046875 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH2) = N3.frac (103898310926066288084558170116782342672793267377206450250312064968352558877953963309844220913696) (5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875 + (103898310926066288084558170116782342672793267377206450250312064968352558877953963309844220913696 : Int) * 3) * (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 : Int) = (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963 : Int) * 3 * 5569797357102788429081563614176582329988780744054958278006259852464798730528682492954300079816796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH2)) = N3.frac (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963) (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963 : Int) * 16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 = (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963 : Int) * 16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH2)) = q11EdgeS002G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 1 4 q11EdgeS002G039082P06LogH2 q11EdgeS002G039082P06LogH1 q11EdgeS002G039082P06LogH2_exact hBridge32
theorem q11EdgeS002G039082P06LogH0_exact : hsum (q11EdgeS002G039082P06LogY ^ 2) 0 6 = q11EdgeS002G039082P06LogH0 := by
  have hBridge1 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt2 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge6 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge8 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P06LogH0 = N3.frac (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124) (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P06LogH1 = N3.frac (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963) (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625) := rfl
  have hInt19 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442406849177294849169 : Int) * (5570109052035566627945817288686932677016799123857089897357010788659703788205316354844229612479537963 : Int) * (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) = (821418131761661237344863909047604283205439693161508887114287557977709801911135097464293664341866679607090530082964834249 : Int) * 4743639507114469575214225 * 16709392071308365287244690842529746989966342232164874834018779557394396191586047478862900239450390625 := rfl
  have hBridge23 : ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH1) = N3.frac (821418131761661237344863909047604283205439693161508887114287557977709801911135097464293664341866679607090530082964834249) (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 + (821418131761661237344863909047604283205439693161508887114287557977709801911135097464293664341866679607090530082964834249 : Int) * 1) * (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) = (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124 : Int) * 1 * 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH1)) = N3.frac (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124) (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124 : Int) * 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 = (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124 : Int) * 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P06LogY ^ 2) * q11EdgeS002G039082P06LogH1)) = q11EdgeS002G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 0 5 q11EdgeS002G039082P06LogH1 q11EdgeS002G039082P06LogH0 q11EdgeS002G039082P06LogH1_exact hBridge32
theorem q11EdgeS002G039082P06LogP0_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P06LogP0 := by
  have hBridge1 : q11EdgeS002G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P06LogP1_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P06LogP1 := by
  have hBridge1 : q11EdgeS002G039082P06LogP1 = N3.frac (442406849177294849169) (4743639507114469575214225) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (442406849177294849169 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 1 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP0 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442406849177294849169 : Int) * 4743639507114469575214225 = (442406849177294849169 : Int) * 4743639507114469575214225 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP0 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 0 q11EdgeS002G039082P06LogP0 q11EdgeS002G039082P06LogP1 q11EdgeS002G039082P06LogP0_exact hBridge19
theorem q11EdgeS002G039082P06LogP2_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P06LogP2 := by
  have hBridge1 : q11EdgeS002G039082P06LogP2 = N3.frac (195723820198981712161008580503858459990561) (22502115773457207847684514680423875114454642350625) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP1 = N3.frac (442406849177294849169) (4743639507114469575214225) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22502115773457207847684514680423875114454642350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442406849177294849169 : Int) * (442406849177294849169 : Int) * (22502115773457207847684514680423875114454642350625 : Int) = (195723820198981712161008580503858459990561 : Int) * 4743639507114469575214225 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP1 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (195723820198981712161008580503858459990561) (22502115773457207847684514680423875114454642350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22502115773457207847684514680423875114454642350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22502115773457207847684514680423875114454642350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195723820198981712161008580503858459990561 : Int) * 22502115773457207847684514680423875114454642350625 = (195723820198981712161008580503858459990561 : Int) * 22502115773457207847684514680423875114454642350625 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP1 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 1 q11EdgeS002G039082P06LogP1 q11EdgeS002G039082P06LogP2 q11EdgeS002G039082P06LogP1_exact hBridge19
theorem q11EdgeS002G039082P06LogP3_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P06LogP3 := by
  have hBridge1 : q11EdgeS002G039082P06LogP3 = N3.frac (86589558603174877466735724987650242949763041438840133658693809) (106741925376635280754195660924760154979680785175598600054922090491937640625) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP2 = N3.frac (195723820198981712161008580503858459990561) (22502115773457207847684514680423875114454642350625) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (22502115773457207847684514680423875114454642350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106741925376635280754195660924760154979680785175598600054922090491937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195723820198981712161008580503858459990561 : Int) * (442406849177294849169 : Int) * (106741925376635280754195660924760154979680785175598600054922090491937640625 : Int) = (86589558603174877466735724987650242949763041438840133658693809 : Int) * 22502115773457207847684514680423875114454642350625 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP2 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (86589558603174877466735724987650242949763041438840133658693809) (106741925376635280754195660924760154979680785175598600054922090491937640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106741925376635280754195660924760154979680785175598600054922090491937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106741925376635280754195660924760154979680785175598600054922090491937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86589558603174877466735724987650242949763041438840133658693809 : Int) * 106741925376635280754195660924760154979680785175598600054922090491937640625 = (86589558603174877466735724987650242949763041438840133658693809 : Int) * 106741925376635280754195660924760154979680785175598600054922090491937640625 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP2 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 2 q11EdgeS002G039082P06LogP2 q11EdgeS002G039082P06LogP3 q11EdgeS002G039082P06LogP2_exact hBridge19
theorem q11EdgeS002G039082P06LogP4_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P06LogP4 := by
  have hBridge1 : q11EdgeS002G039082P06LogP4 = N3.frac (38307813793283321668179830632511875073958446671118133822871427730819759992209094721) (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP3 = N3.frac (86589558603174877466735724987650242949763041438840133658693809) (106741925376635280754195660924760154979680785175598600054922090491937640625) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (106741925376635280754195660924760154979680785175598600054922090491937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86589558603174877466735724987650242949763041438840133658693809 : Int) * (442406849177294849169 : Int) * (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 : Int) = (38307813793283321668179830632511875073958446671118133822871427730819759992209094721 : Int) * 106741925376635280754195660924760154979680785175598600054922090491937640625 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP3 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (38307813793283321668179830632511875073958446671118133822871427730819759992209094721) (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38307813793283321668179830632511875073958446671118133822871427730819759992209094721 : Int) * 506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 = (38307813793283321668179830632511875073958446671118133822871427730819759992209094721 : Int) * 506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP3 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 3 q11EdgeS002G039082P06LogP3 q11EdgeS002G039082P06LogP4 q11EdgeS002G039082P06LogP3_exact hBridge19
theorem q11EdgeS002G039082P06LogP5_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P06LogP5 := by
  have hBridge1 : q11EdgeS002G039082P06LogP5 = N3.frac (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849) (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP4 = N3.frac (38307813793283321668179830632511875073958446671118133822871427730819759992209094721) (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38307813793283321668179830632511875073958446671118133822871427730819759992209094721 : Int) * (442406849177294849169 : Int) * (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 : Int) = (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849 : Int) * 506345214282071675371051237652416575453525522186814388909659986587708975502607499359481825437890625 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP4 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849) (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849 : Int) * 2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 = (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849 : Int) * 2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP4 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 4 q11EdgeS002G039082P06LogP4 q11EdgeS002G039082P06LogP5 q11EdgeS002G039082P06LogP4_exact hBridge19
theorem q11EdgeS002G039082P06LogP6_exact : (q11EdgeS002G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P06LogP6 := by
  have hBridge1 : q11EdgeS002G039082P06LogP6 = N3.frac (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481) (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625) := rfl
  have hBridge2 : q11EdgeS002G039082P06LogP5 = N3.frac (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849) (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625) := rfl
  have hBridge3 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hInt4 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge8 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge10 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge9.trans hBridge8
  have hInt11 : (2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16947639199156989771947166695926508145310757107542746413666292159229937347104863425203636192669729136849 : Int) * (442406849177294849169 : Int) * (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 : Int) = (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481 : Int) * 2401919162706776962686422013378088208476649683979387209360834985007390221336036772752336029316194291823306397794666494140625 * 4743639507114469575214225 := rfl
  have hBridge15 : (q11EdgeS002G039082P06LogP5 * (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481) (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481 : Int) * 11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 = (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481 : Int) * 11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 := rfl
  have hBridge19 : (q11EdgeS002G039082P06LogP5 * (q11EdgeS002G039082P06LogY ^ 2)) = q11EdgeS002G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06LogY ^ 2) 5 q11EdgeS002G039082P06LogP5 q11EdgeS002G039082P06LogP6 q11EdgeS002G039082P06LogP5_exact hBridge19
def q11EdgeS002G039082P06LogPositive : QI := ⟨((370443064293 : Rat) / 549755813888), ((185221532147 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082P06LogPositive_exact : logPos q11EdgeS002G039082P06LogArgument q11EdgeS002G039082P06LogK = q11EdgeS002G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P06LogArgument q11EdgeS002G039082P06LogK q11EdgeS002G039082P06LogDown q11EdgeS002G039082P06LogUp q11EdgeS002G039082P06LogY q11EdgeS002G039082P06LogH0 q11EdgeS002G039082P06LogP6 q11EdgeS002G039082P06LogPositive
    q11EdgeS002G039082P06LogDown_exact q11EdgeS002G039082P06LogUp_exact q11EdgeS002G039082P06LogY_exact q11EdgeS002G039082P06LogH0_exact q11EdgeS002G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06LogDown = N3.frac (1078478158039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P06LogUp = N3.frac (134809769755) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G039082P06LogY = N3.frac (-21033469737) (2177989785815) := rfl
  have hBridge7 : q11EdgeS002G039082P06LogH0 = N3.frac (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124) (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875) := rfl
  have hBridge8 : q11EdgeS002G039082P06LogP6 = N3.frac (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481) (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1078478158039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078478158038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2177989785815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177989785814 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21033469737 : Int) * 1 < (0 : Int) * 2177989785815 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21033469736 rfl
  have hBridge16 : q11EdgeS002G039082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082P06LogY) = N3.frac (21033469737) (2177989785815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21033469737) (2177989785815))
  have hInt18 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21033469737 : Int) * (26421932207906308250787987011068017897526351963466420811856299122639270144498315635373160616142479076735977466271414400381124 : Int) * (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) = (-555744911488062926724342531200448238496194891183581491761886438388852740152072938964095300521673107340681882775933733018602372920044388 : Int) * 2177989785815 * 26421110789774546589550642147158970293243146523773259302969184835081292434696404500275696322478137210056370375741331435546875 := rfl
  have hBridge22 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0) = N3.frac (-555744911488062926724342531200448238496194891183581491761886438388852740152072938964095300521673107340681882775933733018602372920044388) (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-555744911488062926724342531200448238496194891183581491761886438388852740152072938964095300521673107340681882775933733018602372920044388 : Int) * (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) = (-1111489822976125853448685062400896476992389782367162983523772876777705480304145877928190601043346214681363765551867466037204745840088776 : Int) * 1 * 57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) = N3.frac (-1111489822976125853448685062400896476992389782367162983523772876777705480304145877928190601043346214681363765551867466037204745840088776) (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24815664164140480237825373897162279589698937045219005172105580649908547497779290504347473135426523783929477599577522986886387564202514383711224072981204833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21033469737 : Int) * (7497751659092656436917545065992036230930956526084061189691140789309303796870240973663964631139195157006584929550728014928481 : Int) * (24815664164140480237825373897162279589698937045219005172105580649908547497779290504347473135426523783929477599577522986886387564202514383711224072981204833984375 : Int) = (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 2177989785815 * 11393838633111174923090728056304146634834220555276440573184452094555263968199350563191462546930853400756804779027339236110836987590454763691650390625 := rfl
  have hBridge32 : ((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) = N3.frac (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497) (24815664164140480237825373897162279589698937045219005172105580649908547497779290504347473135426523783929477599577522986886387564202514383711224072981204833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2177989785815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21033469737 : Int) * (-21033469737 : Int) * (4743639507114469575214225 : Int) = (442406849177294849169 : Int) * 2177989785815 * 2177989785815 := rfl
  have hBridge37 : (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) = N3.frac (442406849177294849169) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082P06LogY ^ 2) = (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogY) := pow_two q11EdgeS002G039082P06LogY
  have hBridge39 : (q11EdgeS002G039082P06LogY ^ 2) = N3.frac (442406849177294849169) (4743639507114469575214225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4743639507114469575214225 - (442406849177294849169 : Int) * 1) * (4743639507114469575214225 : Int) = (4743197100265292280365056 : Int) * 1 * 4743639507114469575214225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2)) = N3.frac (4743197100265292280365056) (4743639507114469575214225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24815664164140480237825373897162279589698937045219005172105580649908547497779290504347473135426523783929477599577522986886387564202514383711224072981204833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4743639507114469575214225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24813349776679832425335336075406232036347709070846667942186418810992324722651842957200682892939192774063303412073597071074826367415540547497855706726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4743197100265292280365056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 4743639507114469575214225 * (24813349776679832425335336075406232036347709070846667942186418810992324722651842957200682892939192774063303412073597071074826367415540547497855706726400000000000 : Int) = (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 24815664164140480237825373897162279589698937045219005172105580649908547497779290504347473135426523783929477599577522986886387564202514383711224072981204833984375 * (4743197100265292280365056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))) = N3.frac (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497) (24813349776679832425335336075406232036347709070846667942186418810992324722651842957200682892939192774063303412073597071074826367415540547497855706726400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24813349776679832425335336075406232036347709070846667942186418810992324722651842957200682892939192774063303412073597071074826367415540547497855706726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * (12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 : Int) = (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 1 * 24813349776679832425335336075406232036347709070846667942186418810992324722651842957200682892939192774063303412073597071074826367415540547497855706726400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2)))) = N3.frac (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497) (12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G039082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G039082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((134809769755 : Int) * 1099511627776 - (1078478158039 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078478158039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1078478158039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1078478158039 : Int) = (1 : Int) * 1099511627776 * (1078478158039 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) / q11EdgeS002G039082P06LogDown) = N3.frac (1) (1078478158039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1111489822976125853448685062400896476992389782367162983523772876777705480304145877928190601043346214681363765551867466037204745840088776 : Int) * 12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 - (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125) * (27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000 : Int) = (-527201530531474318705272029832008890530582019891420050829269241807710458236705014885546738909989834641792966107247561021322007926436904695948866544321405156039 : Int) * 57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 * 12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) = N3.frac (-527201530531474318705272029832008890530582019891420050829269241807710458236705014885546738909989834641792966107247561021322007926436904695948866544321405156039) (27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-527201530531474318705272029832008890530582019891420050829269241807710458236705014885546738909989834641792966107247561021322007926436904695948866544321405156039 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000) * (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Int) = (898048449766466677287627533245752570729063709567248261535532738046901003745440132708046196841557100789745459291760697218662274721033102832689200335337741420057987391541 : Int) * 27294684754347815667868869682946855239982479977931334736405060692091557194917027252920751182233112051469633753280956778182309004157094602247641277399040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogK : Rat) * L2.lo)) = N3.frac (898048449766466677287627533245752570729063709567248261535532738046901003745440132708046196841557100789745459291760697218662274721033102832689200335337741420057987391541) (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1111489822976125853448685062400896476992389782367162983523772876777705480304145877928190601043346214681363765551867466037204745840088776 : Int) * 12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 + (157703732617066930044843433709877161946293817427851752151424826168943534544009408835458414076504629169434967625425514708316289332879497 : Int) * 57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125) * (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) = (-2636007652657371593526356679677926877180449112901558636848783390574568878444977743081557977792189205001970450451128122004768312062896764118420749763241702431261 : Int) * 57544909430015450218714141807186477419736588439029582834898311072503850207957801912106065941844141232150855778737173525149664758642578125 * 12406674888339916212667668037703116018173854535423333971093209405496162361325921478600341446469596387031651706036798535537413183707770273748927853363200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) = N3.frac (-2636007652657371593526356679677926877180449112901558636848783390574568878444977743081557977792189205001970450451128122004768312062896764118420749763241702431261) (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078478158039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2636007652657371593526356679677926877180449112901558636848783390574568878444977743081557977792189205001970450451128122004768312062896764118420749763241702431261 : Int) * 1078478158039 + (1 : Int) * 136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000) * (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) = (-2636007652530828999451119119632311114628348116656458547361298591469334337111453917685200060013991793313809157896226070519026860558259404172829143286441702431261 : Int) * 136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 * 1078478158039 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) / q11EdgeS002G039082P06LogDown)) = N3.frac (-2636007652530828999451119119632311114628348116656458547361298591469334337111453917685200060013991793313809157896226070519026860558259404172829143286441702431261) (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2636007652530828999451119119632311114628348116656458547361298591469334337111453917685200060013991793313809157896226070519026860558259404172829143286441702431261 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000) * (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Int) = (898048449767702444809226307203755231045117482333023417619370238217397826282101230952216034932480367549118109961205787988632307414786324543605477039009135915762794094539 : Int) * 136473423771739078339344348414734276199912399889656673682025303460457785974585136264603755911165560257348168766404783890911545020785473011238206386995200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) / q11EdgeS002G039082P06LogDown)) + ((q11EdgeS002G039082P06LogK : Rat) * L2.hi)) = N3.frac (898048449767702444809226307203755231045117482333023417619370238217397826282101230952216034932480367549118109961205787988632307414786324543605477039009135915762794094539) (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740886128586 : Int) * 1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 ≤ (898048449766466677287627533245752570729063709567248261535532738046901003745440132708046196841557100789745459291760697218662274721033102832689200335337741420057987391541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000245871723974122951674531328924572209406310715150380801974328530369901561508424968463418577424527340465152316952028436999292478786741162611360167335493183729163042816 rfl
  have hInt115 : (898048449766466677287627533245752570729063709567248261535532738046901003745440132708046196841557100789745459291760697218662274721033102832689200335337741420057987391541 : Int) * 1099511627776 < ((740886128586 : Int)+1) * 1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332502407296915313955985121158714843805363219457278073124054025575663164596549546365557635242551647047700558292469689247683764364821393712761749080664506816270836957183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogK : Rat) * L2.lo))) = N3.frac (740886128586) 1099511627776 := root129_rdn_cert (740886128586 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740886128588 : Int)-1) * 1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 < (898048449767702444809226307203755231045117482333023417619370238217397826282101230952216034932480367549118109961205787988632307414786324543605477039009135915762794094539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026238351928865878573398184683967474638096228703361264009584852344382401906484634787851690066743995089687300849354136600859145848957713194200808299574151584495922315263 rfl
  have hInt119 : (898048449767702444809226307203755231045117482333023417619370238217397826282101230952216034932480367549118109961205787988632307414786324543605477039009135915762794094539 : Int) * 1099511627776 ≤ (740886128588 : Int) * 1332748279020889436907659652487639416014769530172428453926028354106033066158057971334021053819976174388165710609421717684683056843608134875373109248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306509927092023558334261467803671941376673301469067189916443501761650664251573336546169363753232179298478409760067581083823910994650421681172300948425848415504077684736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) / q11EdgeS002G039082P06LogDown)) + ((q11EdgeS002G039082P06LogK : Rat) * L2.hi))) = N3.frac (740886128588) 1099511627776 := root129_rup_cert (740886128588 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082P06LogPositive.lo = N3.frac (370443064293) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G039082P06LogPositive.hi = N3.frac (185221532147) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740886128586 : Int) * 549755813888 = (370443064293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogK : Rat) * L2.lo))) = q11EdgeS002G039082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740886128588 : Int) * 274877906944 = (185221532147 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082P06LogY * q11EdgeS002G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P06LogY) * q11EdgeS002G039082P06LogP6) / ((1 : Rat) - (q11EdgeS002G039082P06LogY ^ 2))))) + ((q11EdgeS002G039082P06LogUp - q11EdgeS002G039082P06LogDown) / q11EdgeS002G039082P06LogDown)) + ((q11EdgeS002G039082P06LogK : Rat) * L2.hi))) = q11EdgeS002G039082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082P06LogValue : QI := ⟨((370443064293 : Rat) / 549755813888), ((185221532147 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082P06LogValue_exact : logI q11EdgeS002G039082P06LogArgument = q11EdgeS002G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P06LogArgument q11EdgeS002G039082P06LogK q11EdgeS002G039082P06LogPositive q11EdgeS002G039082P06LogValue q11EdgeS002G039082P06LogK_exact q11EdgeS002G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06LogArgument = N3.frac (3117227843367342679329830095679487521544961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (3117227843367342679329830095679487521544961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3117227843367342679329830095679487521544960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P06LogPositive.lo = N3.frac (370443064293) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G039082P06LogPositive.hi = N3.frac (185221532147) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G039082P06LogValue.lo = N3.frac (370443064293) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G039082P06LogValue.hi = N3.frac (185221532147) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (370443064293 : Int) * 549755813888 = (370443064293 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G039082P06LogPositive.lo = q11EdgeS002G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185221532147 : Int) * 274877906944 = (185221532147 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G039082P06LogPositive.hi = q11EdgeS002G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P06AtanMagnitude : Rat := ((1745853921920922193281 : Rat) / 263100601825000000000)
def q11EdgeS002G039082P06AtanReduced : Rat := ((263100601825000000000 : Rat) / 1745853921920922193281)
def q11EdgeS002G039082P06AtanRatio : Rat := ((-693451514620922193281 : Rat) / 7246516289508688773124)
def q11EdgeS002G039082P06AtanDown : Rat := ((-105217179285 : Rat) / 1099511627776)
def q11EdgeS002G039082P06AtanUp : Rat := ((-26304294821 : Rat) / 274877906944)
def q11EdgeS002G039082P06AtanIndex : Nat := 1
theorem q11EdgeS002G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P06AtanArgument = q11EdgeS002G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P06AtanArgument = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (1745853921920922193281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745853921920922193281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P06AtanMagnitude = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1745853921920922193281 : Int) * 263100601825000000000 = (1745853921920922193281 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082P06AtanArgument = q11EdgeS002G039082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P06AtanMagnitude = q11EdgeS002G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P06AtanMagnitude = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (1745853921920922193281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482753320095922193280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (1745853921920922193281 : Int) = (263100601825000000000 : Int) * 1 * (1745853921920922193281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P06AtanMagnitude) = N3.frac (263100601825000000000) (1745853921920922193281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P06AtanReduced = N3.frac (263100601825000000000) (1745853921920922193281) := rfl
  have hInt14 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 1745853921920922193281 = (263100601825000000000 : Int) * 1745853921920922193281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P06AtanMagnitude) = q11EdgeS002G039082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P06AtanIndex_exact : atIdx q11EdgeS002G039082P06AtanReduced = q11EdgeS002G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P06AtanReduced = N3.frac (263100601825000000000) (1745853921920922193281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1745853921920922193281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1745853921920922193280 rfl
  have hInt12 : (1 : Int) * 1745853921920922193281 ≤ (263100601825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358950892679077806719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1745853921920922193281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1745853921920922193280 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263100601825000000000 : Int) * 8 < (3 : Int) * 1745853921920922193281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132756951162766579842 rfl
  have hBridge25 : q11EdgeS002G039082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G039082P06AtanIndex]
theorem q11EdgeS002G039082P06AtanRatio_exact : (q11EdgeS002G039082P06AtanReduced - (q11EdgeS002G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P06AtanReduced * ((q11EdgeS002G039082P06AtanIndex : Rat) / 4)) = q11EdgeS002G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P06AtanReduced = N3.frac (263100601825000000000) (1745853921920922193281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G039082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G039082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6983415687683688773124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 4 - (1 : Int) * 1745853921920922193281) * (6983415687683688773124 : Int) = (-693451514620922193281 : Int) * 1745853921920922193281 * 4 := rfl
  have hBridge16 : (q11EdgeS002G039082P06AtanReduced - ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-693451514620922193281) (6983415687683688773124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (1 : Int) * (1745853921920922193281 : Int) = (65775150456250000000 : Int) * 1745853921920922193281 * 4 := rfl
  have hBridge22 : (q11EdgeS002G039082P06AtanReduced * ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (65775150456250000000) (1745853921920922193281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1745853921920922193281 + (65775150456250000000 : Int) * 1) * (1745853921920922193281 : Int) = (1811629072377172193281 : Int) * 1 * 1745853921920922193281 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P06AtanReduced * ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1811629072377172193281) (1745853921920922193281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6983415687683688773124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1745853921920922193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7246516289508688773124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1811629072377172193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-693451514620922193281 : Int) * 1745853921920922193281 * (7246516289508688773124 : Int) = (-693451514620922193281 : Int) * 6983415687683688773124 * (1811629072377172193281 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P06AtanReduced - ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P06AtanReduced * ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-693451514620922193281) (7246516289508688773124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P06AtanRatio = N3.frac (-693451514620922193281) (7246516289508688773124) := rfl
  have hInt35 : (7246516289508688773124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7246516289508688773124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-693451514620922193281 : Int) * 7246516289508688773124 = (-693451514620922193281 : Int) * 7246516289508688773124 := rfl
  have hBridge38 : ((q11EdgeS002G039082P06AtanReduced - ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P06AtanReduced * ((q11EdgeS002G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P06AtanDown_exact : rdn q11EdgeS002G039082P06AtanRatio = q11EdgeS002G039082P06AtanDown := by
  have hBridge1 : q11EdgeS002G039082P06AtanRatio = N3.frac (-693451514620922193281) (7246516289508688773124) := rfl
  have hInt2 : 0 < (7246516289508688773124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105217179285 : Int) * 7246516289508688773124 ≤ (-693451514620922193281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325846886418197363284 rfl
  have hInt4 : (-693451514620922193281 : Int) * 1099511627776 < ((-105217179285 : Int)+1) * 7246516289508688773124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6920669403090491409839 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P06AtanRatio) = N3.frac (-105217179285) 1099511627776 := root129_rdn_cert (-105217179285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105217179285 : Int) * 1099511627776 = (-105217179285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P06AtanRatio) = q11EdgeS002G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P06AtanUp_exact : rup q11EdgeS002G039082P06AtanRatio = q11EdgeS002G039082P06AtanUp := by
  have hBridge1 : q11EdgeS002G039082P06AtanRatio = N3.frac (-693451514620922193281) (7246516289508688773124) := rfl
  have hInt2 : 0 < (7246516289508688773124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105217179284 : Int)-1) * 7246516289508688773124 < (-693451514620922193281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325846886418197363283 rfl
  have hInt4 : (-693451514620922193281 : Int) * 1099511627776 ≤ (-105217179284 : Int) * 7246516289508688773124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6920669403090491409840 rfl
  have hBridge5 : (rup q11EdgeS002G039082P06AtanRatio) = N3.frac (-105217179284) 1099511627776 := root129_rup_cert (-105217179284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P06AtanUp = N3.frac (-26304294821) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105217179284 : Int) * 274877906944 = (-26304294821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P06AtanRatio) = q11EdgeS002G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P06AtanH0 : Rat := ((198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G039082P06AtanH1 : Rat := ((163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G039082P06AtanH2 : Rat := ((135163626770625526683299308078061304948517346923856791514283015426391267877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G039082P06AtanH3 : Rat := ((15962871789260717174624431115772668152176439780311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G039082P06AtanH4 : Rat := ((13198548122410694423766911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P06AtanP1 : Rat := ((11070654816691833111225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P06AtanP2 : Rat := ((122559398070342084985781252872987263221000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P06AtanP3 : Rat := ((1356812790578284359592188544696616685946627489569242877151419515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P06AtanP4 : Rat := ((15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P06AtanP5 : Rat := ((166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P06AtanP6 : Rat := ((1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P06AtanH6_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 6 0 = q11EdgeS002G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P06AtanH5_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 5 1 = q11EdgeS002G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11070654816691833111225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH6)) = q11EdgeS002G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 5 0 q11EdgeS002G039082P06AtanH6 q11EdgeS002G039082P06AtanH5 q11EdgeS002G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_af7977a0d9daef32 : q11EdgeS002G039082P06AtanH4 = N3.frac (13198548122410694423766911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanH4_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 4 2 = q11EdgeS002G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH4 = N3.frac (13198548122410694423766911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7977a0d9daef32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11070654816691833111225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11070654816691833111225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH5) = N3.frac (-11070654816691833111225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11070654816691833111225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198548122410694423766911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH5)) = N3.frac (13198548122410694423766911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198548122410694423766911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198548122410694423766911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH5)) = q11EdgeS002G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 4 1 q11EdgeS002G039082P06AtanH5 q11EdgeS002G039082P06AtanH4 q11EdgeS002G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6fe2eacf8c1b0bdd : q11EdgeS002G039082P06AtanH3 = N3.frac (15962871789260717174624431115772668152176439780311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanH3_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 3 3 = q11EdgeS002G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH3 = N3.frac (15962871789260717174624431115772668152176439780311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fe2eacf8c1b0bdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH4 = N3.frac (13198548122410694423766911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7977a0d9daef32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11070654816691833111225 : Int) * (13198548122410694423766911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16235174482744989373728863443777866291259741775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH4) = N3.frac (-16235174482744989373728863443777866291259741775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16235174482744989373728863443777866291259741775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15962871789260717174624431115772668152176439780311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH4)) = N3.frac (15962871789260717174624431115772668152176439780311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15962871789260717174624431115772668152176439780311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15962871789260717174624431115772668152176439780311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH4)) = q11EdgeS002G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 3 2 q11EdgeS002G039082P06AtanH4 q11EdgeS002G039082P06AtanH3 q11EdgeS002G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab07cce5d3be6fcd : q11EdgeS002G039082P06AtanH2 = N3.frac (135163626770625526683299308078061304948517346923856791514283015426391267877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanH2_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 2 4 = q11EdgeS002G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH2 = N3.frac (135163626770625526683299308078061304948517346923856791514283015426391267877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab07cce5d3be6fcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH3 = N3.frac (15962871789260717174624431115772668152176439780311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fe2eacf8c1b0bdd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11070654816691833111225 : Int) * (15962871789260717174624431115772668152176439780311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-176719443462013338922919895828684154039782627113173652216132414628090975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH3) = N3.frac (-176719443462013338922919895828684154039782627113173652216132414628090975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-176719443462013338922919895828684154039782627113173652216132414628090975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135163626770625526683299308078061304948517346923856791514283015426391267877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH3)) = N3.frac (135163626770625526683299308078061304948517346923856791514283015426391267877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135163626770625526683299308078061304948517346923856791514283015426391267877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135163626770625526683299308078061304948517346923856791514283015426391267877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH3)) = q11EdgeS002G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 2 3 q11EdgeS002G039082P06AtanH3 q11EdgeS002G039082P06AtanH2 q11EdgeS002G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8796794e8e8d841 : q11EdgeS002G039082P06AtanH1 = N3.frac (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanH1_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 1 5 = q11EdgeS002G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH1 = N3.frac (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8796794e8e8d841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH2 = N3.frac (135163626770625526683299308078061304948517346923856791514283015426391267877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab07cce5d3be6fcd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11070654816691833111225 : Int) * (135163626770625526683299308078061304948517346923856791514283015426391267877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-299269971149952537348436109861713661025416625310190843769023944953370676162094217292303462123865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH2) = N3.frac (-299269971149952537348436109861713661025416625310190843769023944953370676162094217292303462123865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-299269971149952537348436109861713661025416625310190843769023944953370676162094217292303462123865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH2)) = N3.frac (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH2)) = q11EdgeS002G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 1 4 q11EdgeS002G039082P06AtanH2 q11EdgeS002G039082P06AtanH1 q11EdgeS002G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3134f7a127931a8f : q11EdgeS002G039082P06AtanH0 = N3.frac (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanH0_exact : hsum (-q11EdgeS002G039082P06AtanDown ^ 2) 0 6 = q11EdgeS002G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge8 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (-11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P06AtanH0 = N3.frac (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3134f7a127931a8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P06AtanH1 = N3.frac (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8796794e8e8d841
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11070654816691833111225 : Int) * (163573191852460218732371363045470371841331998345531690754615131967450806856623039699891170307744757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-603620781421032010730077273231993834909464877944470264265579475711178261648955041029971153098634364942904369316163865775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH1) = N3.frac (-603620781421032010730077273231993834909464877944470264265579475711178261648955041029971153098634364942904369316163865775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-603620781421032010730077273231993834909464877944470264265579475711178261648955041029971153098634364942904369316163865775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH1)) = N3.frac (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P06AtanDown ^ 2)) * q11EdgeS002G039082P06AtanH1)) = q11EdgeS002G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P06AtanDown ^ 2) 0 5 q11EdgeS002G039082P06AtanH1 q11EdgeS002G039082P06AtanH0 q11EdgeS002G039082P06AtanH1_exact hBridge33
theorem q11EdgeS002G039082P06AtanP0_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b4f0d74255552c8 : q11EdgeS002G039082P06AtanP1 = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP1_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP1 = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b4f0d74255552c8
  have hBridge2 : q11EdgeS002G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP0 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11070654816691833111225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11070654816691833111225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP0 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 0 q11EdgeS002G039082P06AtanP0 q11EdgeS002G039082P06AtanP1 q11EdgeS002G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6058282c06ddbe59 : q11EdgeS002G039082P06AtanP2 = N3.frac (122559398070342084985781252872987263221000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP2_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP2 = N3.frac (122559398070342084985781252872987263221000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6058282c06ddbe59
  have hBridge2 : q11EdgeS002G039082P06AtanP1 = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b4f0d74255552c8
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11070654816691833111225 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (122559398070342084985781252872987263221000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP1 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (122559398070342084985781252872987263221000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122559398070342084985781252872987263221000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (122559398070342084985781252872987263221000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP1 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 1 q11EdgeS002G039082P06AtanP1 q11EdgeS002G039082P06AtanP2 q11EdgeS002G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f141298e97062ab2 : q11EdgeS002G039082P06AtanP3 = N3.frac (1356812790578284359592188544696616685946627489569242877151419515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP3_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP3 = N3.frac (1356812790578284359592188544696616685946627489569242877151419515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f141298e97062ab2
  have hBridge2 : q11EdgeS002G039082P06AtanP2 = N3.frac (122559398070342084985781252872987263221000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6058282c06ddbe59
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122559398070342084985781252872987263221000625 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1356812790578284359592188544696616685946627489569242877151419515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP2 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (1356812790578284359592188544696616685946627489569242877151419515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1356812790578284359592188544696616685946627489569242877151419515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1356812790578284359592188544696616685946627489569242877151419515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP2 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 2 q11EdgeS002G039082P06AtanP2 q11EdgeS002G039082P06AtanP3 q11EdgeS002G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_024b9e3caf6dac50 : q11EdgeS002G039082P06AtanP4 = N3.frac (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP4_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP4 = N3.frac (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_024b9e3caf6dac50
  have hBridge2 : q11EdgeS002G039082P06AtanP3 = N3.frac (1356812790578284359592188544696616685946627489569242877151419515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f141298e97062ab2
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1356812790578284359592188544696616685946627489569242877151419515625 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP3 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP3 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 3 q11EdgeS002G039082P06AtanP3 q11EdgeS002G039082P06AtanP4 q11EdgeS002G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef43fc0544af9fda : q11EdgeS002G039082P06AtanP5 = N3.frac (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP5_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP5 = N3.frac (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef43fc0544af9fda
  have hBridge2 : q11EdgeS002G039082P06AtanP4 = N3.frac (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_024b9e3caf6dac50
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15020806055364571184792386743745051246265256431927432453814859356657630528920026250390625 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP4 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP4 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 4 q11EdgeS002G039082P06AtanP4 q11EdgeS002G039082P06AtanP5 q11EdgeS002G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_942d5ac74d8799c3 : q11EdgeS002G039082P06AtanP6 = N3.frac (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanP6_exact : (q11EdgeS002G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P06AtanP6 = N3.frac (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_942d5ac74d8799c3
  have hBridge2 : q11EdgeS002G039082P06AtanP5 = N3.frac (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef43fc0544af9fda
  have hBridge3 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105217179285 : Int) * (-105217179285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11070654816691833111225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P06AtanDown ^ 2) = (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanDown) := pow_two q11EdgeS002G039082P06AtanDown
  have hBridge10 : (q11EdgeS002G039082P06AtanDown ^ 2) = N3.frac (11070654816691833111225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166290158907415643609086853149188610782251848743493162276262968327093229346989366333692678637516416965322265625 : Int) * (11070654816691833111225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P06AtanP5 * (q11EdgeS002G039082P06AtanDown ^ 2)) = N3.frac (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P06AtanP5 * (q11EdgeS002G039082P06AtanDown ^ 2)) = q11EdgeS002G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P06AtanDown ^ 2) 5 q11EdgeS002G039082P06AtanP5 q11EdgeS002G039082P06AtanP6 q11EdgeS002G039082P06AtanP5_exact hBridge19
def q11EdgeS002G039082P06AtanSeries : QI := ⟨((-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785 : Rat) / (1001 * 2 ^ 520)), ((-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G039082P06AtanShifted : QI := ⟨((245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211 : Rat) / (477313995361328125 * 2 ^ 520)), ((245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G039082P06AtanPositive : QI := ⟨((2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G039082P06AtanValue : QI := ⟨((1562649696987 : Rat) / 1099511627776), ((1562649696989 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e60bb7a5a4056185 : q11EdgeS002G039082P06AtanSeries.lo = N3.frac (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37174473026f7715 : q11EdgeS002G039082P06AtanSeries.hi = N3.frac (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanSeries_exact : atser q11EdgeS002G039082P06AtanRatio = q11EdgeS002G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P06AtanRatio q11EdgeS002G039082P06AtanDown q11EdgeS002G039082P06AtanUp q11EdgeS002G039082P06AtanH0 q11EdgeS002G039082P06AtanP6 q11EdgeS002G039082P06AtanSeries
    q11EdgeS002G039082P06AtanDown_exact q11EdgeS002G039082P06AtanUp_exact q11EdgeS002G039082P06AtanH0_exact q11EdgeS002G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06AtanDown = N3.frac (-105217179285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P06AtanUp = N3.frac (-26304294821) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G039082P06AtanH0 = N3.frac (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3134f7a127931a8f
  have hBridge7 : q11EdgeS002G039082P06AtanP6 = N3.frac (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_942d5ac74d8799c3
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-105217179285 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105217179284 rfl
  have hBridge11 : q11EdgeS002G039082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-105217179285 : Int) * (198229619831270929392775698970999920488477881169905740223695190977918688633647816945452721049471978655621639872585393124177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-20857161449384224827328256902422888649756921999810897815667172914315985138118614039098560016153386532792235355599521864818737677073445 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) = N3.frac (-20857161449384224827328256902422888649756921999810897815667172914315985138118614039098560016153386532792235355599521864818737677073445) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G039082P06AtanDown) = N3.frac (105217179285) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-105217179285) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (105217179285 : Int) * (1840940948676831331037694003620660005744333802298877003144499134224890935095226905822643244219991317161006121689570775962109619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) = N3.frac (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat)) = N3.frac (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-20857161449384224827328256902422888649756921999810897815667172914315985138118614039098560016153386532792235355599521864818737677073445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) - (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat))) = N3.frac (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-20857161449384224827328256902422888649756921999810897815667172914315985138118614039098560016153386532792235355599521864818737677073445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (193698613850028145683498235071924422954430699549366686794018274167267629027485787897696864639688866398872878316794095449101856163942208251953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-327791893000394207861017297934742665064162337199112061266774700974364690846014724010188126717603422365454464669662435911305463290654923971872664211847411861535 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) + (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat))) = N3.frac (-327791893000394207861017297934742665064162337199112061266774700974364690846014724010188126717603422365454464669662435911305463290654923971872664211847411861535) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26304294821 : Int) * 1099511627776 - (-105217179285 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G039082P06AtanUp - q11EdgeS002G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-327791893000394207861017297934742665064162337199112061266774700974364690846014724010188126717603422365454464669662435911305463290654923971872664211847411861535 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) + (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P06AtanUp - q11EdgeS002G039082P06AtanDown)) = N3.frac (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G039082P06AtanSeries.lo = N3.frac (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e60bb7a5a4056185
  have hBridge53 : q11EdgeS002G039082P06AtanSeries.hi = N3.frac (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37174473026f7715
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) - (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat))) = q11EdgeS002G039082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G039082P06AtanDown * q11EdgeS002G039082P06AtanH0) + (((-q11EdgeS002G039082P06AtanDown) * q11EdgeS002G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P06AtanUp - q11EdgeS002G039082P06AtanDown)) = q11EdgeS002G039082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f6c93bc3a068e917 : q11EdgeS002G039082P06AtanShifted.lo = N3.frac (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d86ad9bba89c9292 : q11EdgeS002G039082P06AtanShifted.hi = N3.frac (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanShifted_exact : atanS q11EdgeS002G039082P06AtanReduced = q11EdgeS002G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P06AtanReduced q11EdgeS002G039082P06AtanRatio q11EdgeS002G039082P06AtanIndex q11EdgeS002G039082P06AtanSeries q11EdgeS002G039082P06AtanShifted
    q11EdgeS002G039082P06AtanIndex_exact q11EdgeS002G039082P06AtanRatio_exact q11EdgeS002G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082P06AtanSeries.lo = N3.frac (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e60bb7a5a4056185
  have hBridge9 : q11EdgeS002G039082P06AtanSeries.hi = N3.frac (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37174473026f7715
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-327791893000424037447550202269177923792363413560247043594505303444130969660236483225058359528939667682608976755087862334566249581354085657721911311918212642785 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G039082P06AtanSeries.lo) = N3.frac (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-327791892997269337562150989711129686237139377727057714525967064852354674729429726899629541331862995956287909206531449153252935261136580548217696638255815395359 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G039082P06AtanSeries.hi) = N3.frac (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082P06AtanShifted.lo = N3.frac (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6c93bc3a068e917
  have hBridge21 : q11EdgeS002G039082P06AtanShifted.hi = N3.frac (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d86ad9bba89c9292
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G039082P06AtanSeries.lo) = q11EdgeS002G039082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G039082P06AtanSeries.hi) = q11EdgeS002G039082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3bd821dd3cee04a6 : q11EdgeS002G039082P06AtanPositive.lo = N3.frac (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95056987943cdd7b : q11EdgeS002G039082P06AtanPositive.hi = N3.frac (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P06AtanPositive_exact : atanP q11EdgeS002G039082P06AtanMagnitude = q11EdgeS002G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P06AtanMagnitude q11EdgeS002G039082P06AtanReduced q11EdgeS002G039082P06AtanShifted q11EdgeS002G039082P06AtanPositive
    q11EdgeS002G039082P06AtanReduced_exact q11EdgeS002G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06AtanMagnitude = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (1745853921920922193281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482753320095922193280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P06AtanShifted.lo = N3.frac (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6c93bc3a068e917
  have hBridge24 : q11EdgeS002G039082P06AtanShifted.hi = N3.frac (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d86ad9bba89c9292
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (245053028195881478518719309006746698394544089381138624178003514156315924083006829204071098031385390986470465699174232752819417905574555745873102657778353488594289767037642837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P06AtanShifted.hi) = N3.frac (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (245053028194377200387105160382403313709065440941221153399049512096751455868203794303370744922188859006673221746967368781659679399295384065232226944596803649630596814729271211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P06AtanShifted.lo) = N3.frac (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P06AtanPositive.lo = N3.frac (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bd821dd3cee04a6
  have hBridge46 : q11EdgeS002G039082P06AtanPositive.hi = N3.frac (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95056987943cdd7b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P06AtanShifted.hi) = q11EdgeS002G039082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P06AtanShifted.lo) = q11EdgeS002G039082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P06AtanValue_exact : atanI q11EdgeS002G039082P06AtanArgument = q11EdgeS002G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P06AtanArgument q11EdgeS002G039082P06AtanMagnitude q11EdgeS002G039082P06AtanPositive q11EdgeS002G039082P06AtanValue
    q11EdgeS002G039082P06AtanMagnitude_exact q11EdgeS002G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06AtanArgument = N3.frac (1745853921920922193281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (1745853921920922193281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745853921920922193281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P06AtanPositive.lo = N3.frac (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bd821dd3cee04a6
  have hBridge10 : q11EdgeS002G039082P06AtanPositive.hi = N3.frac (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95056987943cdd7b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1562649696987 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 986294690819287302959889982480227536435789870357290786449076130252999285530871740041054071144376254544168269251282688508716330143973277681554680544683396630328577462766665728 rfl
  have hInt13 : (2328432858299729291478277205200519796819837334389075437809527855473974870826404465530218451713046536956493626078364999959428272701062343743805094228734418082904034647645247403 : Int) * 1099511627776 < ((1562649696987 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 652037308432731702981711460781985839248639473687263140687311199479115679569667874678022610064738776109850516154561127031396906757242361541636247513799291369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P06AtanPositive.lo) = N3.frac (1562649696987) 1099511627776 := root129_rdn_cert (1562649696987 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1562649696989 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1001933997693006233997953732312690789004797439038499977294510856458494699693214731336957658914888321799679532269632139610430776945831469383814103713036462979257458715938258943 rfl
  have hInt17 : (2328432858301233569618083013821123276535023990045303975466904004253762108676889437079579379647745767009886253436617439083858105134370734502146536126422046117983682240246032469 : Int) * 1099511627776 ≤ (1562649696989 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 636398001559012771943647710949522586679631905006053949841876473273620265407324883382119022294226708854339253136211675929682459955384169839376824345446225020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G039082P06AtanPositive.hi) = N3.frac (1562649696989) 1099511627776 := root129_rup_cert (1562649696989 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P06AtanValue.lo = N3.frac (1562649696987) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082P06AtanValue.hi = N3.frac (1562649696989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1562649696987 : Int) * 1099511627776 = (1562649696987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P06AtanPositive.lo) = q11EdgeS002G039082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1562649696989 : Int) * 1099511627776 = (1562649696989 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P06AtanPositive.hi) = q11EdgeS002G039082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P06 : EV := ⟨⟨((-683595509415 : Rat) / 1099511627776), ((-170898877353 : Rat) / 274877906944)⟩, ⟨((370443064293 : Rat) / 1099511627776), ((185221532147 : Rat) / 549755813888)⟩, ⟨((1562649696987 : Rat) / 1099511627776), ((1562649696989 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082P06AtU_exact : edge q11EdgeS002G039082P06U q11EdgeS002G039082Y = q11EdgeS002G039082P06 := by
  refine q11Edge082_exact q11EdgeS002G039082P06U q11EdgeS002G039082Y q11EdgeS002G039082P06LogArgument q11EdgeS002G039082P06AtanArgument q11EdgeS002G039082P06LogValue q11EdgeS002G039082P06AtanValue q11EdgeS002G039082P06
    q11EdgeS002G039082P06LogArgument_exact q11EdgeS002G039082P06AtanArgument_exact q11EdgeS002G039082P06LogValue_exact q11EdgeS002G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P06U = N3.frac (1745853921920922193281) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (1745853921920922193281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745853921920922193281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P06LogValue.lo = N3.frac (370443064293) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G039082P06LogValue.hi = N3.frac (185221532147) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (370443064293 : Int) * (1099511627776 : Int) = (370443064293 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) = N3.frac (370443064293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185221532147 : Int) * (549755813888 : Int) = (185221532147 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) = N3.frac (185221532147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P06AtanValue.lo = N3.frac (1562649696987) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082P06AtanValue.hi = N3.frac (1562649696989) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((370443064293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729068563483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-729068563483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1745853921920922193281 : Int) * (-729068563483 : Int) * (1386000345083259633554654494720000 : Int) = (-1272847210906048387377992344557723 : Int) * 1260559970508674845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1272847210906048387377992344557723) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (254779475199128609109311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1562649696987 : Int) * (254779475199128609109311488 : Int) = (75576116860098086250234375 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.lo) = N3.frac (75576116860098086250234375) (254779475199128609109311488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (254779475199128609109311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1272847210906048387377992344557723 : Int) * 254779475199128609109311488 + (75576116860098086250234375 : Int) * 1386000345083259633554654494720000) * (1386000345083259633554654494720000 : Int) = (-861713135187114798176717344557723 : Int) * 1386000345083259633554654494720000 * 254779475199128609109311488 := rfl
  have hBridge57 : ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.lo)) = N3.frac (-861713135187114798176717344557723) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185221532147 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364534281741 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-364534281741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1745853921920922193281 : Int) * (-364534281741 : Int) * (693000172541629816777327247360000 : Int) = (-636423605452151266728035711182221 : Int) * 1260559970508674845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636423605452151266728035711182221) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1562649696989 : Int) * (4331251078385186354858295296 : Int) = (1284793986623311845015390625 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.hi) = N3.frac (1284793986623311845015390625) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636423605452151266728035711182221 : Int) * 4331251078385186354858295296 + (1284793986623311845015390625 : Int) * 693000172541629816777327247360000) * (693000172541629816777327247360000 : Int) = (-430856567592421371525573211182221 : Int) * 693000172541629816777327247360000 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.hi)) = N3.frac (-430856567592421371525573211182221) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386000345083259633554654494720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-683595509415 : Int) * 1386000345083259633554654494720000 ≤ (-861713135187114798176717344557723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011725704240062143523557266685952 rfl
  have hInt80 : (-861713135187114798176717344557723 : Int) * 1099511627776 < ((-683595509415 : Int)+1) * 1386000345083259633554654494720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374274640843197490031097228034047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.lo))) = N3.frac (-683595509415) 1099511627776 := root129_rdn_cert (-683595509415 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693000172541629816777327247360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-683595509412 : Int)-1) * 693000172541629816777327247360000 < (-430856567592421371525573211182221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368938021793415809241042338709503 rfl
  have hInt84 : (-430856567592421371525573211182221 : Int) * 1099511627776 ≤ (-683595509412 : Int) * 693000172541629816777327247360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324062150748214007536284908650496 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.hi))) = N3.frac (-683595509412) 1099511627776 := root129_rup_cert (-683595509412 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P06.g.lo = N3.frac (-683595509415) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-683595509415 : Int) * 1099511627776 = (-683595509415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.lo))) = q11EdgeS002G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P06.g.hi = N3.frac (-170898877353) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-683595509412 : Int) * 274877906944 = (-170898877353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P06AtanValue.hi))) = q11EdgeS002G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P06.l.lo = N3.frac (370443064293) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (370443064293 : Int) * 1099511627776 = (370443064293 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.lo) = q11EdgeS002G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P06.l.hi = N3.frac (185221532147) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185221532147 : Int) * 549755813888 = (185221532147 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P06LogValue.hi) = q11EdgeS002G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P06.a.lo = N3.frac (1562649696987) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1562649696987 : Int) * 1099511627776 = (1562649696987 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082P06AtanValue.lo = q11EdgeS002G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P06.a.hi = N3.frac (1562649696989) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1562649696989 : Int) * 1099511627776 = (1562649696989 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082P06AtanValue.hi = q11EdgeS002G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P06_exact : edge (q11EdgeS002G039082X - pinnedEdge 6) q11EdgeS002G039082Y = q11EdgeS002G039082P06 := by
  rw [q11EdgeS002G039082P06U_exact]
  exact q11EdgeS002G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
