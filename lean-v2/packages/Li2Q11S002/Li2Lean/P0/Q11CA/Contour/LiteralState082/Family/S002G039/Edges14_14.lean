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
def q11EdgeS002G039082E0U : Rat := ((3006413892429597038281 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082E0LogArgument : Rat := ((9107746419274357865215287014603806979434961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082E0AtanArgument : Rat := ((3006413892429597038281 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082E0U_exact : q11EdgeS002G039082X = q11EdgeS002G039082E0U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082E0U = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006413892429597038281 : Int) * 1260559970508674845000 = (3006413892429597038281 : Int) * 1260559970508674845000 := rfl
  have hBridge6 : q11EdgeS002G039082X = q11EdgeS002G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G039082E0LogArgument_exact : q11EdgeS002G039082E0U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082E0LogArgument := by
  have hBridge1 : q11EdgeS002G039082E0U = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006413892429597038281 : Int) * (3006413892429597038281 : Int) * (1589011439248831194964659397935774025000000 : Int) = (9038524492593680671884662014603806979434961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082E0U * q11EdgeS002G039082E0U) = N3.frac (9038524492593680671884662014603806979434961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0U ^ 2) = (q11EdgeS002G039082E0U * q11EdgeS002G039082E0U) := pow_two q11EdgeS002G039082E0U
  have hBridge8 : (q11EdgeS002G039082E0U ^ 2) = N3.frac (9038524492593680671884662014603806979434961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9038524492593680671884662014603806979434961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082E0U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082E0LogArgument = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 = (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082E0U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082E0AtanArgument_exact : q11EdgeS002G039082E0U / q11EdgeS002G039082Y = q11EdgeS002G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G039082E0U = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3006413892429597038281 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (3006413892429597038281 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082E0U / q11EdgeS002G039082Y) = N3.frac (3006413892429597038281) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082E0AtanArgument = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3006413892429597038281 : Int) * 263100601825000000000 = (3006413892429597038281 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082E0U / q11EdgeS002G039082Y) = q11EdgeS002G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082E0LogK : Int := 3
def q11EdgeS002G039082E0LogDown : Rat := ((98469959485 : Rat) / 137438953472)
def q11EdgeS002G039082E0LogUp : Rat := ((787759675881 : Rat) / 1099511627776)
def q11EdgeS002G039082E0LogY : Rat := ((-38968993987 : Rat) / 235908912957)
theorem q11EdgeS002G039082E0LogK_exact : logRed q11EdgeS002G039082E0LogArgument = q11EdgeS002G039082E0LogK := by
  have hBridge1 : q11EdgeS002G039082E0LogArgument = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (663085867451391098609442998328886283790641 : Int) * 9107746419274357865215287014603806979434961 + (-3800613252857852850655205414254538588972136 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082E0LogArgument.num = (9107746419274357865215287014603806979434961 : Int) ∧ q11EdgeS002G039082E0LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (663085867451391098609442998328886283790641) (-3800613252857852850655205414254538588972136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9107746419274357865215287014603806979434961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9107746419274357865215287014603806979434961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9107746419274357865215287014603806979434961 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9107746419274357865215287014603806979434961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082E0LogArgument / pow2z (2 : Int)) = N3.frac (9107746419274357865215287014603806979434961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6356045756995324779858637591743096100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356045756995324779858637591743096099999999 rfl
  have hInt41 : (4 : Int) * 6356045756995324779858637591743096100000000 < (9107746419274357865215287014603806979434961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899056229841774476211310676839036538304882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9107746419274357865215287014603806979434961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G039082E0LogDown_exact : rdn (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK) = q11EdgeS002G039082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogArgument = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12712091513990649559717275183486192200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9107746419274357865215287014603806979434961 : Int) * 1 * (12712091513990649559717275183486192200000000 : Int) = (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK) = N3.frac (9107746419274357865215287014603806979434961) (12712091513990649559717275183486192200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12712091513990649559717275183486192200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787759675880 : Int) * 12712091513990649559717275183486192200000000 ≤ (9107746419274357865215287014603806979434961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9212014606463231126216999757659589833076736 rfl
  have hInt18 : (9107746419274357865215287014603806979434961 : Int) * 1099511627776 < ((787759675880 : Int)+1) * 12712091513990649559717275183486192200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3500076907527418433500275425826602366923263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK)) = N3.frac (787759675880) 1099511627776 := root129_rdn_cert (787759675880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082E0LogDown = N3.frac (98469959485) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787759675880 : Int) * 137438953472 = (98469959485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK)) = q11EdgeS002G039082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082E0LogUp_exact : rup (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK) = q11EdgeS002G039082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogArgument = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12712091513990649559717275183486192200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9107746419274357865215287014603806979434961 : Int) * 1 * (12712091513990649559717275183486192200000000 : Int) = (9107746419274357865215287014603806979434961 : Int) * 1589011439248831194964659397935774025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK) = N3.frac (9107746419274357865215287014603806979434961) (12712091513990649559717275183486192200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12712091513990649559717275183486192200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787759675881 : Int)-1) * 12712091513990649559717275183486192200000000 < (9107746419274357865215287014603806979434961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9212014606463231126216999757659589833076735 rfl
  have hInt18 : (9107746419274357865215287014603806979434961 : Int) * 1099511627776 ≤ (787759675881 : Int) * 12712091513990649559717275183486192200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3500076907527418433500275425826602366923264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK)) = N3.frac (787759675881) 1099511627776 := root129_rup_cert (787759675881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082E0LogUp = N3.frac (787759675881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787759675881 : Int) * 1099511627776 = (787759675881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082E0LogArgument / pow2z q11EdgeS002G039082E0LogK)) = q11EdgeS002G039082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082E0LogY_exact : logCoordinate q11EdgeS002G039082E0LogDown = q11EdgeS002G039082E0LogY := by
  have hBridge1 : q11EdgeS002G039082E0LogDown = N3.frac (98469959485) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((98469959485 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-38968993987 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082E0LogDown - (1 : Rat)) = N3.frac (-38968993987) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((98469959485 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235908912957 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082E0LogDown + (1 : Rat)) = N3.frac (235908912957) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-38968993987 : Int) * 137438953472 * (235908912957 : Int) = (-38968993987 : Int) * 137438953472 * (235908912957 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082E0LogDown - (1 : Rat)) / (q11EdgeS002G039082E0LogDown + (1 : Rat))) = N3.frac (-38968993987) (235908912957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082E0LogDown = ((q11EdgeS002G039082E0LogDown - (1 : Rat)) / (q11EdgeS002G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082E0LogDown = N3.frac (-38968993987) (235908912957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt23 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-38968993987 : Int) * 235908912957 = (-38968993987 : Int) * 235908912957 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082E0LogDown = q11EdgeS002G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082E0LogH0 : Rat := ((299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276 : Rat) / 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805)
def q11EdgeS002G039082E0LogH1 : Rat := ((1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559 : Rat) / 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445)
def q11EdgeS002G039082E0LogH2 : Rat := ((19533805115402944326214477314454811961846947865728632514636628446176 : Rat) / 95762084600917337359017726992330173291965721100189423720871189782805)
def q11EdgeS002G039082E0LogH3 : Rat := ((351606498819753521836198922092837601078004269 : Rat) / 2408978523971211452282026835390860410993442623)
def q11EdgeS002G039082E0LogH4 : Rat := ((702413478977909098460 : Rat) / 6183668356950378053761)
def q11EdgeS002G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082E0LogP1 : Rat := ((1518582492358842156169 : Rat) / 55653015212553402483849)
def q11EdgeS002G039082E0LogP2 : Rat := ((2306092786098792895628314079340016984756561 : Rat) / 3097258102248700438648320216931106242705854801)
def q11EdgeS002G039082E0LogP3 : Rat := ((3501992130724651181324608452878291906270656248025138354809374809 : Rat) / 172371752281651207246231908586194311925538297980340962697568141609049)
def q11EdgeS002G039082E0LogP4 : Rat := ((5318063938096892963842772107643116578458453093381328221227152877767581435436432546721 : Rat) / 9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601)
def q11EdgeS002G039082E0LogP5 : Rat := ((8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849 : Rat) / 533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249)
def q11EdgeS002G039082E0LogP6 : Rat := ((12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481 : Rat) / 29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401)
theorem q11EdgeS002G039082E0LogH6_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 6 0 = q11EdgeS002G039082E0LogH6 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082E0LogH5_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 5 1 = q11EdgeS002G039082E0LogH5 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55653015212553402483849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH6)) = q11EdgeS002G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 5 0 q11EdgeS002G039082E0LogH6 q11EdgeS002G039082E0LogH5 q11EdgeS002G039082E0LogH6_exact hBridge32
theorem q11EdgeS002G039082E0LogH4_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 4 2 = q11EdgeS002G039082E0LogH4 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH4 = N3.frac (702413478977909098460) (6183668356950378053761) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (1 : Int) * (55653015212553402483849 : Int) = (138052953850803832379 : Int) * 55653015212553402483849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH5) = N3.frac (138052953850803832379) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6183668356950378053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55653015212553402483849 + (138052953850803832379 : Int) * 9) * (6183668356950378053761 : Int) = (702413478977909098460 : Int) * 9 * 55653015212553402483849 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH5)) = N3.frac (702413478977909098460) (6183668356950378053761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6183668356950378053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6183668356950378053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702413478977909098460 : Int) * 6183668356950378053761 = (702413478977909098460 : Int) * 6183668356950378053761 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH5)) = q11EdgeS002G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 4 1 q11EdgeS002G039082E0LogH5 q11EdgeS002G039082E0LogH4 q11EdgeS002G039082E0LogH5_exact hBridge32
theorem q11EdgeS002G039082E0LogH3_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 3 3 = q11EdgeS002G039082E0LogH3 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH3 = N3.frac (351606498819753521836198922092837601078004269) (2408978523971211452282026835390860410993442623) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH4 = N3.frac (702413478977909098460) (6183668356950378053761) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6183668356950378053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344139789138744493183146690770122915856206089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (702413478977909098460 : Int) * (344139789138744493183146690770122915856206089 : Int) = (1066672811572718379007461617530669317399740 : Int) * 55653015212553402483849 * 6183668356950378053761 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH4) = N3.frac (1066672811572718379007461617530669317399740) (344139789138744493183146690770122915856206089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344139789138744493183146690770122915856206089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2408978523971211452282026835390860410993442623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344139789138744493183146690770122915856206089 + (1066672811572718379007461617530669317399740 : Int) * 7) * (2408978523971211452282026835390860410993442623 : Int) = (351606498819753521836198922092837601078004269 : Int) * 7 * 344139789138744493183146690770122915856206089 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH4)) = N3.frac (351606498819753521836198922092837601078004269) (2408978523971211452282026835390860410993442623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2408978523971211452282026835390860410993442623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2408978523971211452282026835390860410993442623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351606498819753521836198922092837601078004269 : Int) * 2408978523971211452282026835390860410993442623 = (351606498819753521836198922092837601078004269 : Int) * 2408978523971211452282026835390860410993442623 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH4)) = q11EdgeS002G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 3 2 q11EdgeS002G039082E0LogH4 q11EdgeS002G039082E0LogH3 q11EdgeS002G039082E0LogH4_exact hBridge32
theorem q11EdgeS002G039082E0LogH2_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 2 4 = q11EdgeS002G039082E0LogH2 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH2 = N3.frac (19533805115402944326214477314454811961846947865728632514636628446176) (95762084600917337359017726992330173291965721100189423720871189782805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH3 = N3.frac (351606498819753521836198922092837601078004269) (2408978523971211452282026835390860410993442623) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2408978523971211452282026835390860410993442623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19152416920183467471803545398466034658393144220037884744174237956561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (351606498819753521836198922092837601078004269 : Int) * (19152416920183467471803545398466034658393144220037884744174237956561 : Int) = (76277639043895370882186383197755460690760729138149554092478097923 : Int) * 55653015212553402483849 * 2408978523971211452282026835390860410993442623 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH3) = N3.frac (76277639043895370882186383197755460690760729138149554092478097923) (19152416920183467471803545398466034658393144220037884744174237956561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19152416920183467471803545398466034658393144220037884744174237956561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95762084600917337359017726992330173291965721100189423720871189782805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19152416920183467471803545398466034658393144220037884744174237956561 + (76277639043895370882186383197755460690760729138149554092478097923 : Int) * 5) * (95762084600917337359017726992330173291965721100189423720871189782805 : Int) = (19533805115402944326214477314454811961846947865728632514636628446176 : Int) * 5 * 19152416920183467471803545398466034658393144220037884744174237956561 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH3)) = N3.frac (19533805115402944326214477314454811961846947865728632514636628446176) (95762084600917337359017726992330173291965721100189423720871189782805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95762084600917337359017726992330173291965721100189423720871189782805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95762084600917337359017726992330173291965721100189423720871189782805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19533805115402944326214477314454811961846947865728632514636628446176 : Int) * 95762084600917337359017726992330173291965721100189423720871189782805 = (19533805115402944326214477314454811961846947865728632514636628446176 : Int) * 95762084600917337359017726992330173291965721100189423720871189782805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH3)) = q11EdgeS002G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 2 3 q11EdgeS002G039082E0LogH3 q11EdgeS002G039082E0LogH2 q11EdgeS002G039082E0LogH3_exact hBridge32
theorem q11EdgeS002G039082E0LogH1_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 1 5 = q11EdgeS002G039082E0LogH1 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH1 = N3.frac (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559) (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH2 = N3.frac (19533805115402944326214477314454811961846947865728632514636628446176) (95762084600917337359017726992330173291965721100189423720871189782805) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95762084600917337359017726992330173291965721100189423720871189782805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (19533805115402944326214477314454811961846947865728632514636628446176 : Int) * (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) = (29663694457400503524836276301932123919475248367638879895538912892064086153762316002859744 : Int) * 55653015212553402483849 * 95762084600917337359017726992330173291965721100189423720871189782805 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH2) = N3.frac (29663694457400503524836276301932123919475248367638879895538912892064086153762316002859744) (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 + (29663694457400503524836276301932123919475248367638879895538912892064086153762316002859744 : Int) * 3) * (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) = (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559 : Int) * 3 * 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH2)) = N3.frac (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559) (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559 : Int) * 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 = (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559 : Int) * 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH2)) = q11EdgeS002G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 1 4 q11EdgeS002G039082E0LogH2 q11EdgeS002G039082E0LogH1 q11EdgeS002G039082E0LogH2_exact hBridge32
theorem q11EdgeS002G039082E0LogH0_exact : hsum (q11EdgeS002G039082E0LogY ^ 2) 0 6 = q11EdgeS002G039082E0LogH0 := by
  have hBridge1 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt2 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge6 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge8 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E0LogH0 = N3.frac (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276) (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E0LogH1 = N3.frac (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559) (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445) := rfl
  have hInt19 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1518582492358842156169 : Int) * (1806146611484293337082388007662006135093055942982130148412794640540902645192978368612998559 : Int) * (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) = (2742782622833295539107925748542208806613803919886111604284078636209875368745249717548985876210693504832049960471 : Int) * 55653015212553402483849 * 5329448751080678500672655194080222033520742083843473805551767182946515677117648157830416445 := rfl
  have hBridge23 : ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH1) = N3.frac (2742782622833295539107925748542208806613803919886111604284078636209875368745249717548985876210693504832049960471) (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 + (2742782622833295539107925748542208806613803919886111604284078636209875368745249717548985876210693504832049960471 : Int) * 1) * (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) = (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276 : Int) * 1 * 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH1)) = N3.frac (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276) (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276 : Int) * 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 = (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276 : Int) * 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082E0LogY ^ 2) * q11EdgeS002G039082E0LogH1)) = q11EdgeS002G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 0 5 q11EdgeS002G039082E0LogH1 q11EdgeS002G039082E0LogH0 q11EdgeS002G039082E0LogH1_exact hBridge32
theorem q11EdgeS002G039082E0LogP0_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082E0LogP0 := by
  have hBridge1 : q11EdgeS002G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082E0LogP1_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082E0LogP1 := by
  have hBridge1 : q11EdgeS002G039082E0LogP1 = N3.frac (1518582492358842156169) (55653015212553402483849) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1518582492358842156169 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 1 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP0 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1518582492358842156169 : Int) * 55653015212553402483849 = (1518582492358842156169 : Int) * 55653015212553402483849 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP0 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 0 q11EdgeS002G039082E0LogP0 q11EdgeS002G039082E0LogP1 q11EdgeS002G039082E0LogP0_exact hBridge19
theorem q11EdgeS002G039082E0LogP2_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082E0LogP2 := by
  have hBridge1 : q11EdgeS002G039082E0LogP2 = N3.frac (2306092786098792895628314079340016984756561) (3097258102248700438648320216931106242705854801) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP1 = N3.frac (1518582492358842156169) (55653015212553402483849) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3097258102248700438648320216931106242705854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1518582492358842156169 : Int) * (1518582492358842156169 : Int) * (3097258102248700438648320216931106242705854801 : Int) = (2306092786098792895628314079340016984756561 : Int) * 55653015212553402483849 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP1 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (2306092786098792895628314079340016984756561) (3097258102248700438648320216931106242705854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3097258102248700438648320216931106242705854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3097258102248700438648320216931106242705854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2306092786098792895628314079340016984756561 : Int) * 3097258102248700438648320216931106242705854801 = (2306092786098792895628314079340016984756561 : Int) * 3097258102248700438648320216931106242705854801 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP1 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 1 q11EdgeS002G039082E0LogP1 q11EdgeS002G039082E0LogP2 q11EdgeS002G039082E0LogP1_exact hBridge19
theorem q11EdgeS002G039082E0LogP3_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082E0LogP3 := by
  have hBridge1 : q11EdgeS002G039082E0LogP3 = N3.frac (3501992130724651181324608452878291906270656248025138354809374809) (172371752281651207246231908586194311925538297980340962697568141609049) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP2 = N3.frac (2306092786098792895628314079340016984756561) (3097258102248700438648320216931106242705854801) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (3097258102248700438648320216931106242705854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172371752281651207246231908586194311925538297980340962697568141609049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2306092786098792895628314079340016984756561 : Int) * (1518582492358842156169 : Int) * (172371752281651207246231908586194311925538297980340962697568141609049 : Int) = (3501992130724651181324608452878291906270656248025138354809374809 : Int) * 3097258102248700438648320216931106242705854801 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP2 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (3501992130724651181324608452878291906270656248025138354809374809) (172371752281651207246231908586194311925538297980340962697568141609049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172371752281651207246231908586194311925538297980340962697568141609049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172371752281651207246231908586194311925538297980340962697568141609049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3501992130724651181324608452878291906270656248025138354809374809 : Int) * 172371752281651207246231908586194311925538297980340962697568141609049 = (3501992130724651181324608452878291906270656248025138354809374809 : Int) * 172371752281651207246231908586194311925538297980340962697568141609049 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP2 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 2 q11EdgeS002G039082E0LogP2 q11EdgeS002G039082E0LogP3 q11EdgeS002G039082E0LogP2_exact hBridge19
theorem q11EdgeS002G039082E0LogP4_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082E0LogP4 := by
  have hBridge1 : q11EdgeS002G039082E0LogP4 = N3.frac (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721) (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP3 = N3.frac (3501992130724651181324608452878291906270656248025138354809374809) (172371752281651207246231908586194311925538297980340962697568141609049) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (172371752281651207246231908586194311925538297980340962697568141609049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3501992130724651181324608452878291906270656248025138354809374809 : Int) * (1518582492358842156169 : Int) * (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 : Int) = (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721 : Int) * 172371752281651207246231908586194311925538297980340962697568141609049 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP3 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721) (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721 : Int) * 9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 = (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721 : Int) * 9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP3 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 3 q11EdgeS002G039082E0LogP3 q11EdgeS002G039082E0LogP4 q11EdgeS002G039082E0LogP3_exact hBridge19
theorem q11EdgeS002G039082E0LogP5_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082E0LogP5 := by
  have hBridge1 : q11EdgeS002G039082E0LogP5 = N3.frac (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849) (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP4 = N3.frac (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721) (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5318063938096892963842772107643116578458453093381328221227152877767581435436432546721 : Int) * (1518582492358842156169 : Int) * (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 : Int) = (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849 : Int) * 9593007751945221301210779349344399660337335750918252849993180929303728218811766684094749601 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP4 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849) (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849 : Int) * 533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 = (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849 : Int) * 533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP4 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 4 q11EdgeS002G039082E0LogP4 q11EdgeS002G039082E0LogP5 q11EdgeS002G039082E0LogP4_exact hBridge19
theorem q11EdgeS002G039082E0LogP6_exact : (q11EdgeS002G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082E0LogP6 := by
  have hBridge1 : q11EdgeS002G039082E0LogP6 = N3.frac (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481) (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401) := rfl
  have hBridge2 : q11EdgeS002G039082E0LogP5 = N3.frac (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849) (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249) := rfl
  have hBridge3 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hInt4 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge8 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge10 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge9.trans hBridge8
  have hInt11 : (533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8075918789638858984680915176997721519374699734777187282674360837015506186825107069929788127334691470871849 : Int) * (1518582492358842156169 : Int) * (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 : Int) = (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481 : Int) * 533879806353150117984499134276915365606781646459173402362922081064546332658834057100946362244149831363253101694249 * 55653015212553402483849 := rfl
  have hBridge15 : (q11EdgeS002G039082E0LogP5 * (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481) (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481 : Int) * 29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 = (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481 : Int) * 29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 := rfl
  have hBridge19 : (q11EdgeS002G039082E0LogP5 * (q11EdgeS002G039082E0LogY ^ 2)) = q11EdgeS002G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0LogY ^ 2) 5 q11EdgeS002G039082E0LogP5 q11EdgeS002G039082E0LogP6 q11EdgeS002G039082E0LogP5_exact hBridge19
def q11EdgeS002G039082E0LogPositive : QI := ⟨((1919761837193 : Rat) / 1099511627776), ((29996278711 : Rat) / 17179869184)⟩
theorem q11EdgeS002G039082E0LogPositive_exact : logPos q11EdgeS002G039082E0LogArgument q11EdgeS002G039082E0LogK = q11EdgeS002G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082E0LogArgument q11EdgeS002G039082E0LogK q11EdgeS002G039082E0LogDown q11EdgeS002G039082E0LogUp q11EdgeS002G039082E0LogY q11EdgeS002G039082E0LogH0 q11EdgeS002G039082E0LogP6 q11EdgeS002G039082E0LogPositive
    q11EdgeS002G039082E0LogDown_exact q11EdgeS002G039082E0LogUp_exact q11EdgeS002G039082E0LogY_exact q11EdgeS002G039082E0LogH0_exact q11EdgeS002G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0LogDown = N3.frac (98469959485) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G039082E0LogUp = N3.frac (787759675881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082E0LogY = N3.frac (-38968993987) (235908912957) := rfl
  have hBridge7 : q11EdgeS002G039082E0LogH0 = N3.frac (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276) (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805) := rfl
  have hBridge8 : q11EdgeS002G039082E0LogP6 = N3.frac (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481) (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (98469959485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98469959484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235908912957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235908912956 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-38968993987 : Int) * 1 < (0 : Int) * 235908912957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38968993986 rfl
  have hBridge16 : q11EdgeS002G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082E0LogY) = N3.frac (38968993987) (235908912957) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38968993987) (235908912957))
  have hInt18 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-38968993987 : Int) * (299342675041250027752718555902384078588159163063871335139240790338735615734764170329185853789627266484417106457276 : Int) * (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) = (-11665082903734967308459272527863328517466509874834954555982736166455315902750767540421087346933446110602496850733527316399412 : Int) * 235908912957 * 296599892418416732213610630153841869781545359143985223534956711702525740366018920611636867913416572979585056496805 := rfl
  have hBridge22 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0) = N3.frac (-11665082903734967308459272527863328517466509874834954555982736166455315902750767540421087346933446110602496850733527316399412) (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11665082903734967308459272527863328517466509874834954555982736166455315902750767540421087346933446110602496850733527316399412 : Int) * (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) = (-23330165807469934616918545055726657034933019749669909111965472332910631805501535080842174693866892221204993701467054632798824 : Int) * 1 * 69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) = N3.frac (-23330165807469934616918545055726657034933019749669909111965472332910631805501535080842174693866892221204993701467054632798824) (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7009330572243629611322615081654597617651185913398956008407337715333075229322440266142763763496153790423944937860985428495271115757015762519342683757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38968993987 : Int) * (12263948883657382368513082889217658765792116467002308089928737623690206967278864489388076680917820126941835281589736353443786481 : Int) * (7009330572243629611322615081654597617651185913398956008407337715333075229322440266142763763496153790423944937860985428495271115757015762519342683757 : Int) = (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 235908912957 * 29712020984646928171223581505872190689139795718663530208838991659094931570743672256608387113081710635860792996841961318178238786758684401 := rfl
  have hBridge32 : ((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) = N3.frac (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747) (7009330572243629611322615081654597617651185913398956008407337715333075229322440266142763763496153790423944937860985428495271115757015762519342683757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (235908912957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-38968993987 : Int) * (-38968993987 : Int) * (55653015212553402483849 : Int) = (1518582492358842156169 : Int) * 235908912957 * 235908912957 := rfl
  have hBridge37 : (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) = N3.frac (1518582492358842156169) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082E0LogY ^ 2) = (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogY) := pow_two q11EdgeS002G039082E0LogY
  have hBridge39 : (q11EdgeS002G039082E0LogY ^ 2) = N3.frac (1518582492358842156169) (55653015212553402483849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55653015212553402483849 - (1518582492358842156169 : Int) * 1) * (55653015212553402483849 : Int) = (54134432720194560327680 : Int) * 1 * 55653015212553402483849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2)) = N3.frac (54134432720194560327680) (55653015212553402483849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7009330572243629611322615081654597617651185913398956008407337715333075229322440266142763763496153790423944937860985428495271115757015762519342683757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55653015212553402483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6818069655840239752958015049979767920399448442409590904706706819989465321806338668168086282808640041855661072072803669758857985873352584407013130240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54134432720194560327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 55653015212553402483849 * (6818069655840239752958015049979767920399448442409590904706706819989465321806338668168086282808640041855661072072803669758857985873352584407013130240 : Int) = (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 7009330572243629611322615081654597617651185913398956008407337715333075229322440266142763763496153790423944937860985428495271115757015762519342683757 * (54134432720194560327680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))) = N3.frac (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747) (6818069655840239752958015049979767920399448442409590904706706819989465321806338668168086282808640041855661072072803669758857985873352584407013130240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6818069655840239752958015049979767920399448442409590904706706819989465321806338668168086282808640041855661072072803669758857985873352584407013130240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) = (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 1 * 6818069655840239752958015049979767920399448442409590904706706819989465321806338668168086282808640041855661072072803669758857985873352584407013130240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2)))) = N3.frac (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747) (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G039082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G039082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787759675881 : Int) * 137438953472 - (98469959485 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787759675880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (98469959485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (787759675880 : Int) = (1 : Int) * 1099511627776 * (98469959485 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) / q11EdgeS002G039082E0LogDown) = N3.frac (1) (787759675880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23330165807469934616918545055726657034933019749669909111965472332910631805501535080842174693866892221204993701467054632798824 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 - (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385) * (681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024 : Int) = (-227333752521566409317231065213210287454032414843343772439643675224684621026856236599039956815055554726597104351040316925670939238109799053252734647 : Int) * 69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) = N3.frac (-227333752521566409317231065213210287454032414843343772439643675224684621026856236599039956815055554726597104351040316925670939238109799053252734647) (681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-227333752521566409317231065213210287454032414843343772439643675224684621026856236599039956815055554726597104351040316925670939238109799053252734647 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024) * (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Int) = (567647922096503850073160599112969438229126641232257969389934643668828395755163285103050236669718299543959675885784654401253016073519469002676940318548722249558237 : Int) * 681806965584023975295801504997976792039944844240959090470670681998946532180633866816808628280864004185566107207280366975885798587335258440701313024 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogK : Rat) * L2.lo)) = N3.frac (567647922096503850073160599112969438229126641232257969389934643668828395755163285103050236669718299543959675885784654401253016073519469002676940318548722249558237) (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23330165807469934616918545055726657034933019749669909111965472332910631805501535080842174693866892221204993701467054632798824 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 + (477913750304119896086746145240755531578370827894616627871554431716084344058675576039151785488181450167943955787014887758266222120600889747 : Int) * 69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385) * (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) = (-1136668761652004545977915533892559146788651011059977206408985120380314241702112494877848631996974202656622621419313673054324920674016551025061893741 : Int) * 69970558203591837103533048079652601177436712735245714129002290747794088161059138863185735073878296527522169231082698093602385 * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) = N3.frac (-1136668761652004545977915533892559146788651011059977206408985120380314241702112494877848631996974202656622621419313673054324920674016551025061893741) (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787759675880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1136668761652004545977915533892559146788651011059977206408985120380314241702112494877848631996974202656622621419313673054324920674016551025061893741 : Int) * 787759675880 + (1 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120) * (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) = (-1136668761647677039845906537011230979959825840298559932858955290878915730222372125381616619134168205609191826463747140691345242442254672443264439917 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 * 787759675880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) / q11EdgeS002G039082E0LogDown)) = N3.frac (-1136668761647677039845906537011230979959825840298559932858955290878915730222372125381616619134168205609191826463747140691345242442254672443264439917) (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1136668761647677039845906537011230979959825840298559932858955290878915730222372125381616619134168205609191826463747140691345242442254672443264439917 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120) * (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Int) = (567647922188071367043840444306697009424707434278553953774458250723359661134970673203060857065742915406428950856379766629626824491450408517565467263358638638700323 : Int) * 3409034827920119876479007524989883960199724221204795452353353409994732660903169334084043141404320020927830536036401834879428992936676292203506565120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) / q11EdgeS002G039082E0LogDown)) + ((q11EdgeS002G039082E0LogK : Rat) * L2.hi)) = N3.frac (567647922188071367043840444306697009424707434278553953774458250723359661134970673203060857065742915406428950856379766629626824491450408517565467263358638638700323) (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1919761837193 : Int) * 325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 ≤ (567647922096503850073160599112969438229126641232257969389934643668828395755163285103050236669718299543959675885784654401253016073519469002676940318548722249558237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158579266807745099006204553530753683587688624093580663644963402920859819207615183865174031557987837986570801075460981686949050683264666003093566576685660778790912 rfl
  have hInt115 : (567647922096503850073160599112969438229126641232257969389934643668828395755163285103050236669718299543959675885784654401253016073519469002676940318548722249558237 : Int) * 1099511627776 < ((1919761837193 : Int)+1) * 325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166531629104436743461962515426564046381309733794144732735780902689294586472389826175494755578502032173325146956575020937508212589657496263018433423314339221209087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogK : Rat) * L2.lo))) = N3.frac (1919761837193) 1099511627776 := root129_rdn_cert (1919761837193 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1919761837504 : Int)-1) * 325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 < (567647922188071367043840444306697009424707434278553953774458250723359661134970673203060857065742915406428950856379766629626824491450408517565467263358638638700323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53751169870074988185505047106225613252077197018536480440897058210050229599711185778501165554830758124393292792988915108816048045478411783160850508760890786971647 rfl
  have hInt119 : (567647922188071367043840444306697009424707434278553953774458250723359661134970673203060857065742915406428950856379766629626824491450408517565467263358638638700323 : Int) * 1099511627776 ≤ (1919761837504 : Int) * 325110895912181842468167068957317729968998357887725396380744305610154405680005010040668787136489870159895948032036002624457263272922162266112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271359726042106854282662021851092116716921160869188915939847247400104176080293824262167621581659112035502655239047087515641215227443750482951149491239109213028352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) / q11EdgeS002G039082E0LogDown)) + ((q11EdgeS002G039082E0LogK : Rat) * L2.hi))) = N3.frac (1919761837504) 1099511627776 := root129_rup_cert (1919761837504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082E0LogPositive.lo = N3.frac (1919761837193) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082E0LogPositive.hi = N3.frac (29996278711) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1919761837193 : Int) * 1099511627776 = (1919761837193 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogK : Rat) * L2.lo))) = q11EdgeS002G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1919761837504 : Int) * 17179869184 = (29996278711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082E0LogY * q11EdgeS002G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E0LogY) * q11EdgeS002G039082E0LogP6) / ((1 : Rat) - (q11EdgeS002G039082E0LogY ^ 2))))) + ((q11EdgeS002G039082E0LogUp - q11EdgeS002G039082E0LogDown) / q11EdgeS002G039082E0LogDown)) + ((q11EdgeS002G039082E0LogK : Rat) * L2.hi))) = q11EdgeS002G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082E0LogValue : QI := ⟨((1919761837193 : Rat) / 1099511627776), ((29996278711 : Rat) / 17179869184)⟩
theorem q11EdgeS002G039082E0LogValue_exact : logI q11EdgeS002G039082E0LogArgument = q11EdgeS002G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082E0LogArgument q11EdgeS002G039082E0LogK q11EdgeS002G039082E0LogPositive q11EdgeS002G039082E0LogValue q11EdgeS002G039082E0LogK_exact q11EdgeS002G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0LogArgument = N3.frac (9107746419274357865215287014603806979434961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (9107746419274357865215287014603806979434961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9107746419274357865215287014603806979434960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082E0LogPositive.lo = N3.frac (1919761837193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082E0LogPositive.hi = N3.frac (29996278711) (17179869184) := rfl
  have hBridge11 : q11EdgeS002G039082E0LogValue.lo = N3.frac (1919761837193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082E0LogValue.hi = N3.frac (29996278711) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1919761837193 : Int) * 1099511627776 = (1919761837193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082E0LogPositive.lo = q11EdgeS002G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29996278711 : Int) * 17179869184 = (29996278711 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS002G039082E0LogPositive.hi = q11EdgeS002G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082E0AtanMagnitude : Rat := ((3006413892429597038281 : Rat) / 263100601825000000000)
def q11EdgeS002G039082E0AtanReduced : Rat := ((263100601825000000000 : Rat) / 3006413892429597038281)
def q11EdgeS002G039082E0AtanRatio : Rat := ((263100601825000000000 : Rat) / 3006413892429597038281)
def q11EdgeS002G039082E0AtanDown : Rat := ((48110835921 : Rat) / 549755813888)
def q11EdgeS002G039082E0AtanUp : Rat := ((96221671843 : Rat) / 1099511627776)
def q11EdgeS002G039082E0AtanIndex : Nat := 0
theorem q11EdgeS002G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082E0AtanArgument = q11EdgeS002G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082E0AtanArgument = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (3006413892429597038281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006413892429597038281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082E0AtanMagnitude = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006413892429597038281 : Int) * 263100601825000000000 = (3006413892429597038281 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082E0AtanArgument = q11EdgeS002G039082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082E0AtanMagnitude = q11EdgeS002G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G039082E0AtanMagnitude = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (3006413892429597038281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2743313290604597038280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (3006413892429597038281 : Int) = (263100601825000000000 : Int) * 1 * (3006413892429597038281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082E0AtanMagnitude) = N3.frac (263100601825000000000) (3006413892429597038281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082E0AtanReduced = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hInt14 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 3006413892429597038281 = (263100601825000000000 : Int) * 3006413892429597038281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082E0AtanMagnitude) = q11EdgeS002G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082E0AtanIndex_exact : atIdx q11EdgeS002G039082E0AtanReduced = q11EdgeS002G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G039082E0AtanReduced = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3006413892429597038281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006413892429597038280 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 3006413892429597038281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901609077829597038280 rfl
  have hBridge13 : q11EdgeS002G039082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082E0AtanIndex]
theorem q11EdgeS002G039082E0AtanRatio_exact : (q11EdgeS002G039082E0AtanReduced - (q11EdgeS002G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082E0AtanReduced * ((q11EdgeS002G039082E0AtanIndex : Rat) / 4)) = q11EdgeS002G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G039082E0AtanReduced = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 3006413892429597038281) * (3006413892429597038281 : Int) = (263100601825000000000 : Int) * 3006413892429597038281 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082E0AtanReduced - ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (3006413892429597038281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3006413892429597038281 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082E0AtanReduced * ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082E0AtanReduced * ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (3006413892429597038281 : Int) = (263100601825000000000 : Int) * 3006413892429597038281 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082E0AtanReduced - ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082E0AtanReduced * ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (3006413892429597038281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082E0AtanRatio = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hInt35 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3006413892429597038281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 3006413892429597038281 = (263100601825000000000 : Int) * 3006413892429597038281 := rfl
  have hBridge38 : ((q11EdgeS002G039082E0AtanReduced - ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082E0AtanReduced * ((q11EdgeS002G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082E0AtanDown_exact : rdn q11EdgeS002G039082E0AtanRatio = q11EdgeS002G039082E0AtanDown := by
  have hBridge1 : q11EdgeS002G039082E0AtanRatio = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hInt2 : 0 < (3006413892429597038281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96221671842 : Int) * 3006413892429597038281 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860411985430506216398 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((96221671842 : Int)+1) * 3006413892429597038281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146001906999090821882 rfl
  have hBridge5 : (rdn q11EdgeS002G039082E0AtanRatio) = N3.frac (96221671842) 1099511627776 := root129_rdn_cert (96221671842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96221671842 : Int) * 549755813888 = (48110835921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082E0AtanRatio) = q11EdgeS002G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082E0AtanUp_exact : rup q11EdgeS002G039082E0AtanRatio = q11EdgeS002G039082E0AtanUp := by
  have hBridge1 : q11EdgeS002G039082E0AtanRatio = N3.frac (263100601825000000000) (3006413892429597038281) := rfl
  have hInt2 : 0 < (3006413892429597038281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96221671843 : Int)-1) * 3006413892429597038281 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2860411985430506216397 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (96221671843 : Int) * 3006413892429597038281 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146001906999090821883 rfl
  have hBridge5 : (rup q11EdgeS002G039082E0AtanRatio) = N3.frac (96221671843) 1099511627776 := root129_rup_cert (96221671843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082E0AtanUp = N3.frac (96221671843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96221671843 : Int) * 1099511627776 = (96221671843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082E0AtanRatio) = q11EdgeS002G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082E0AtanH0 : Rat := ((968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G039082E0AtanH1 : Rat := ((3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G039082E0AtanH2 : Rat := ((2114178097917717543833541441352631541655557600386518564580886292355633213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G039082E0AtanH3 : Rat := ((998834747667872479624113277277916173629189271751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G039082E0AtanH4 : Rat := ((3303714131143073775177815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082E0AtanP1 : Rat := ((2314652533017383918241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G039082E0AtanP2 : Rat := ((5357616348603791549780293309519409772534081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G039082E0AtanP3 : Rat := ((12401020252231113488673724769166042143066649141965481871490071521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G039082E0AtanP4 : Rat := ((28704052938826624060138874722218516054946086898641310266107835269331963765164306514561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G039082E0AtanP5 : Rat := ((66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G039082E0AtanP6 : Rat := ((153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G039082E0AtanH6_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 6 0 = q11EdgeS002G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082E0AtanH5_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 5 1 = q11EdgeS002G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2314652533017383918241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH6)) = q11EdgeS002G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 5 0 q11EdgeS002G039082E0AtanH6 q11EdgeS002G039082E0AtanH5 q11EdgeS002G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_019983a1840df44b : q11EdgeS002G039082E0AtanH4 = N3.frac (3303714131143073775177815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanH4_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 4 2 = q11EdgeS002G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH4 = N3.frac (3303714131143073775177815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_019983a1840df44b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2314652533017383918241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2314652533017383918241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH5) = N3.frac (-2314652533017383918241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2314652533017383918241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303714131143073775177815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH5)) = N3.frac (3303714131143073775177815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303714131143073775177815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303714131143073775177815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH5)) = q11EdgeS002G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 4 1 q11EdgeS002G039082E0AtanH5 q11EdgeS002G039082E0AtanH4 q11EdgeS002G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e525d382e28c902b : q11EdgeS002G039082E0AtanH3 = N3.frac (998834747667872479624113277277916173629189271751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanH3_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 3 3 = q11EdgeS002G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH3 = N3.frac (998834747667872479624113277277916173629189271751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e525d382e28c902b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH4 = N3.frac (3303714131143073775177815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_019983a1840df44b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2314652533017383918241 : Int) * (3303714131143073775177815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-849661142446182377274292173504057483466335935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH4) = N3.frac (-849661142446182377274292173504057483466335935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-849661142446182377274292173504057483466335935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998834747667872479624113277277916173629189271751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH4)) = N3.frac (998834747667872479624113277277916173629189271751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998834747667872479624113277277916173629189271751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998834747667872479624113277277916173629189271751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH4)) = q11EdgeS002G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 3 2 q11EdgeS002G039082E0AtanH4 q11EdgeS002G039082E0AtanH3 q11EdgeS002G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec40dad0016e688a : q11EdgeS002G039082E0AtanH2 = N3.frac (2114178097917717543833541441352631541655557600386518564580886292355633213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanH2_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 2 4 = q11EdgeS002G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH2 = N3.frac (2114178097917717543833541441352631541655557600386518564580886292355633213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec40dad0016e688a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH3 = N3.frac (998834747667872479624113277277916173629189271751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e525d382e28c902b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2314652533017383918241 : Int) * (998834747667872479624113277277916173629189271751 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2311955378755220539272672845738459539876792608392098881834233714909991 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH3) = N3.frac (-2311955378755220539272672845738459539876792608392098881834233714909991) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2311955378755220539272672845738459539876792608392098881834233714909991 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114178097917717543833541441352631541655557600386518564580886292355633213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH3)) = N3.frac (2114178097917717543833541441352631541655557600386518564580886292355633213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114178097917717543833541441352631541655557600386518564580886292355633213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114178097917717543833541441352631541655557600386518564580886292355633213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH3)) = q11EdgeS002G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 2 3 q11EdgeS002G039082E0AtanH3 q11EdgeS002G039082E0AtanH2 q11EdgeS002G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f1427d71ddf79f2 : q11EdgeS002G039082E0AtanH1 = N3.frac (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanH1_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 1 5 = q11EdgeS002G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH1 = N3.frac (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f1427d71ddf79f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH2 = N3.frac (2114178097917717543833541441352631541655557600386518564580886292355633213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec40dad0016e688a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2314652533017383918241 : Int) * (2114178097917717543833541441352631541655557600386518564580886292355633213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4893587689595119637613959721714673162238690856432394973667057928711247759027006480070576138333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH2) = N3.frac (-4893587689595119637613959721714673162238690856432394973667057928711247759027006480070576138333) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4893587689595119637613959721714673162238690856432394973667057928711247759027006480070576138333 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH2)) = N3.frac (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH2)) = q11EdgeS002G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 1 4 q11EdgeS002G039082E0AtanH2 q11EdgeS002G039082E0AtanH1 q11EdgeS002G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0859e09fd9ec73c : q11EdgeS002G039082E0AtanH0 = N3.frac (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanH0_exact : hsum (-q11EdgeS002G039082E0AtanDown ^ 2) 0 6 = q11EdgeS002G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge8 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (-2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E0AtanH0 = N3.frac (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0859e09fd9ec73c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E0AtanH1 = N3.frac (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f1427d71ddf79f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2314652533017383918241 : Int) * (3197643490171645819689046233628908965365007525506137644882166869227751391197710432742758597641961 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2467144534737449391439707305003049242159065958888260266106303483116339464154542841980469110222895233527806888471636867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH1) = N3.frac (-2467144534737449391439707305003049242159065958888260266106303483116339464154542841980469110222895233527806888471636867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2467144534737449391439707305003049242159065958888260266106303483116339464154542841980469110222895233527806888471636867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH1)) = N3.frac (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082E0AtanDown ^ 2)) * q11EdgeS002G039082E0AtanH1)) = q11EdgeS002G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E0AtanDown ^ 2) 0 5 q11EdgeS002G039082E0AtanH1 q11EdgeS002G039082E0AtanH0 q11EdgeS002G039082E0AtanH1_exact hBridge33
theorem q11EdgeS002G039082E0AtanP0_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_373bc53257566969 : q11EdgeS002G039082E0AtanP1 = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP1_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP1 = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_373bc53257566969
  have hBridge2 : q11EdgeS002G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP0 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2314652533017383918241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2314652533017383918241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP0 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 0 q11EdgeS002G039082E0AtanP0 q11EdgeS002G039082E0AtanP1 q11EdgeS002G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bdb0cdf8e32be792 : q11EdgeS002G039082E0AtanP2 = N3.frac (5357616348603791549780293309519409772534081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP2_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP2 = N3.frac (5357616348603791549780293309519409772534081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdb0cdf8e32be792
  have hBridge2 : q11EdgeS002G039082E0AtanP1 = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_373bc53257566969
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2314652533017383918241 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5357616348603791549780293309519409772534081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP1 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (5357616348603791549780293309519409772534081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5357616348603791549780293309519409772534081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5357616348603791549780293309519409772534081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP1 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 1 q11EdgeS002G039082E0AtanP1 q11EdgeS002G039082E0AtanP2 q11EdgeS002G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e62476e830ce702 : q11EdgeS002G039082E0AtanP3 = N3.frac (12401020252231113488673724769166042143066649141965481871490071521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP3_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP3 = N3.frac (12401020252231113488673724769166042143066649141965481871490071521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e62476e830ce702
  have hBridge2 : q11EdgeS002G039082E0AtanP2 = N3.frac (5357616348603791549780293309519409772534081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bdb0cdf8e32be792
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5357616348603791549780293309519409772534081 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12401020252231113488673724769166042143066649141965481871490071521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP2 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (12401020252231113488673724769166042143066649141965481871490071521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12401020252231113488673724769166042143066649141965481871490071521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12401020252231113488673724769166042143066649141965481871490071521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP2 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 2 q11EdgeS002G039082E0AtanP2 q11EdgeS002G039082E0AtanP3 q11EdgeS002G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a19c58097c52b543 : q11EdgeS002G039082E0AtanP4 = N3.frac (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP4_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP4 = N3.frac (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a19c58097c52b543
  have hBridge2 : q11EdgeS002G039082E0AtanP3 = N3.frac (12401020252231113488673724769166042143066649141965481871490071521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e62476e830ce702
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12401020252231113488673724769166042143066649141965481871490071521 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP3 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP3 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 3 q11EdgeS002G039082E0AtanP3 q11EdgeS002G039082E0AtanP4 q11EdgeS002G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9be66d1daa5f420a : q11EdgeS002G039082E0AtanP5 = N3.frac (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP5_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP5 = N3.frac (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9be66d1daa5f420a
  have hBridge2 : q11EdgeS002G039082E0AtanP4 = N3.frac (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a19c58097c52b543
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28704052938826624060138874722218516054946086898641310266107835269331963765164306514561 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP4 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP4 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 4 q11EdgeS002G039082E0AtanP4 q11EdgeS002G039082E0AtanP5 q11EdgeS002G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4471c3b1e33bc3b3 : q11EdgeS002G039082E0AtanP6 = N3.frac (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanP6_exact : (q11EdgeS002G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G039082E0AtanP6 = N3.frac (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4471c3b1e33bc3b3
  have hBridge2 : q11EdgeS002G039082E0AtanP5 = N3.frac (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9be66d1daa5f420a
  have hBridge3 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48110835921 : Int) * (48110835921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2314652533017383918241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E0AtanDown ^ 2) = (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanDown) := pow_two q11EdgeS002G039082E0AtanDown
  have hBridge10 : (q11EdgeS002G039082E0AtanDown ^ 2) = N3.frac (2314652533017383918241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66439908842720128338113088514688257231358915487613751704194266748957099708513342307898610861393592100007201 : Int) * (2314652533017383918241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E0AtanP5 * (q11EdgeS002G039082E0AtanDown ^ 2)) = N3.frac (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E0AtanP5 * (q11EdgeS002G039082E0AtanDown ^ 2)) = q11EdgeS002G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E0AtanDown ^ 2) 5 q11EdgeS002G039082E0AtanP5 q11EdgeS002G039082E0AtanP6 q11EdgeS002G039082E0AtanP5_exact hBridge19
def q11EdgeS002G039082E0AtanSeries : QI := ⟨((183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Rat) / (5005 * 2 ^ 507)), ((183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G039082E0AtanShifted : QI := ⟨((183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Rat) / (5005 * 2 ^ 507)), ((183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G039082E0AtanPositive : QI := ⟨((59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Rat) / (95462799072265625 * 2 ^ 507)), ((59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G039082E0AtanValue : QI := ⟨((815565835497 : Rat) / 549755813888), ((407782917749 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0b107e2443fe620a : q11EdgeS002G039082E0AtanSeries.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7911fa07b90e3a33 : q11EdgeS002G039082E0AtanSeries.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanSeries_exact : atser q11EdgeS002G039082E0AtanRatio = q11EdgeS002G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082E0AtanRatio q11EdgeS002G039082E0AtanDown q11EdgeS002G039082E0AtanUp q11EdgeS002G039082E0AtanH0 q11EdgeS002G039082E0AtanP6 q11EdgeS002G039082E0AtanSeries
    q11EdgeS002G039082E0AtanDown_exact q11EdgeS002G039082E0AtanUp_exact q11EdgeS002G039082E0AtanH0_exact q11EdgeS002G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0AtanDown = N3.frac (48110835921) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082E0AtanUp = N3.frac (96221671843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082E0AtanH0 = N3.frac (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0859e09fd9ec73c
  have hBridge7 : q11EdgeS002G039082E0AtanP6 = N3.frac (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4471c3b1e33bc3b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48110835921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48110835921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48110835921 : Int) * (968398288144422518399115840762535594915005709665380345632139645997498244985536726623267051410141426155947506792688309373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (46590451147093591333997465806398313530877961638489277622766139532744662440984618472691433491358785829193728257592060214739289387533 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) = N3.frac (46590451147093591333997465806398313530877961638489277622766139532744662440984618472691433491358785829193728257592060214739289387533) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48110835921 : Int) * (153785303296246229611159880410051167440871817556850820915909432362364213498588784530622866411844145563982397901277961677695253441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) = N3.frac (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat)) = N3.frac (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((46590451147093591333997465806398313530877961638489277622766139532744662440984618472691433491358785829193728257592060214739289387533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) - ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat))) = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((46590451147093591333997465806398313530877961638489277622766139532744662440984618472691433491358785829193728257592060214739289387533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7398739493946922808037404636905953915962281483670696934559473638881952091272818377603619725870935698253197152760518770488922223740461654161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (183054297852453093224905054628100717995585038636327610731150517069885095230045866309415213493632215122439912280891423397305276201730603603651734936122489361 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) + ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat))) = N3.frac (183054297852453093224905054628100717995585038636327610731150517069885095230045866309415213493632215122439912280891423397305276201730603603651734936122489361) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96221671843 : Int) * 549755813888 - (48110835921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G039082E0AtanUp - q11EdgeS002G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((183054297852453093224905054628100717995585038636327610731150517069885095230045866309415213493632215122439912280891423397305276201730603603651734936122489361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) + ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G039082E0AtanUp - q11EdgeS002G039082E0AtanDown)) = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082E0AtanSeries.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b107e2443fe620a
  have hBridge52 : q11EdgeS002G039082E0AtanSeries.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7911fa07b90e3a33
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) - ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat))) = q11EdgeS002G039082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanH0) + ((q11EdgeS002G039082E0AtanDown * q11EdgeS002G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G039082E0AtanUp - q11EdgeS002G039082E0AtanDown)) = q11EdgeS002G039082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_752ce261aad041f6 : q11EdgeS002G039082E0AtanShifted.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_429172373701ec90 : q11EdgeS002G039082E0AtanShifted.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanShifted_exact : atanS q11EdgeS002G039082E0AtanReduced = q11EdgeS002G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082E0AtanReduced q11EdgeS002G039082E0AtanRatio q11EdgeS002G039082E0AtanIndex q11EdgeS002G039082E0AtanSeries q11EdgeS002G039082E0AtanShifted
    q11EdgeS002G039082E0AtanIndex_exact q11EdgeS002G039082E0AtanRatio_exact q11EdgeS002G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0AtanSeries.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b107e2443fe620a
  have hBridge5 : q11EdgeS002G039082E0AtanSeries.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7911fa07b90e3a33
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082E0AtanSeries.lo) = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082E0AtanSeries.hi) = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082E0AtanShifted.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752ce261aad041f6
  have hBridge17 : q11EdgeS002G039082E0AtanShifted.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429172373701ec90
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082E0AtanSeries.lo) = q11EdgeS002G039082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082E0AtanSeries.hi) = q11EdgeS002G039082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c043f750f59ece8 : q11EdgeS002G039082E0AtanPositive.lo = N3.frac (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eec76139c96cc1b7 : q11EdgeS002G039082E0AtanPositive.hi = N3.frac (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E0AtanPositive_exact : atanP q11EdgeS002G039082E0AtanMagnitude = q11EdgeS002G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082E0AtanMagnitude q11EdgeS002G039082E0AtanReduced q11EdgeS002G039082E0AtanShifted q11EdgeS002G039082E0AtanPositive
    q11EdgeS002G039082E0AtanReduced_exact q11EdgeS002G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0AtanMagnitude = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (3006413892429597038281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2743313290604597038280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082E0AtanShifted.lo = N3.frac (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752ce261aad041f6
  have hBridge24 : q11EdgeS002G039082E0AtanShifted.hi = N3.frac (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429172373701ec90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (183054297854360362694427947830989499017937919173470156349319240288885349207453701459902631331608549600690983730556332307249446141622170634691143855550954001 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082E0AtanShifted.hi) = N3.frac (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (183054297852447396195494715497538529194014621051812319774408090633245484435343927206304933423481460335250991660403768435497650602277327133539454780648785391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082E0AtanShifted.lo) = N3.frac (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082E0AtanPositive.lo = N3.frac (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c043f750f59ece8
  have hBridge46 : q11EdgeS002G039082E0AtanPositive.hi = N3.frac (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eec76139c96cc1b7
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082E0AtanShifted.hi) = q11EdgeS002G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082E0AtanShifted.lo) = q11EdgeS002G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082E0AtanValue_exact : atanI q11EdgeS002G039082E0AtanArgument = q11EdgeS002G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082E0AtanArgument q11EdgeS002G039082E0AtanMagnitude q11EdgeS002G039082E0AtanPositive q11EdgeS002G039082E0AtanValue
    q11EdgeS002G039082E0AtanMagnitude_exact q11EdgeS002G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0AtanArgument = N3.frac (3006413892429597038281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (3006413892429597038281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006413892429597038281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082E0AtanPositive.lo = N3.frac (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c043f750f59ece8
  have hBridge10 : q11EdgeS002G039082E0AtanPositive.hi = N3.frac (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eec76139c96cc1b7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631131670994 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27361058464109081198107951688887034036494586281460394795990927466015105626758885503957599329855148710395290809350536852197087351721342389824865184364211749133473697234944 rfl
  have hInt13 : (59337761628342083414110709960066063210610776963279797420401018387563454976589064708709487768960272181821881365674855910576393086144887174837054217513759491167409043327219 : Int) * 1099511627776 < ((1631131670994 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12637281361379664064138177297006847205801052000877347565737278826272857388391007433519858707476761217681339693721821925637708471062242552147569582688588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G039082E0AtanPositive.lo) = N3.frac (1631131670994) 1099511627776 := root129_rdn_cert (1631131670994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631131670996 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27480534050221795130779195775097324214683888422177877194697616913046169091049505451319275026073171691032268899031148710135378754855519435551680999902983023354471207927807 rfl
  have hInt17 : (59337761628378570354674265813502798200958630573481366065483329969318616450927265338208603401680657595938589793674178803107549926773363201765162695889574857932019752318733 : Int) * 1099511627776 ≤ (1631131670996 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12517805775266950131466933210796557027611749860159865167030589379241793924100387486158183011258738237044361604041210067699417067928065506420753767149816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G039082E0AtanPositive.hi) = N3.frac (1631131670996) 1099511627776 := root129_rup_cert (1631131670996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082E0AtanValue.lo = N3.frac (815565835497) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082E0AtanValue.hi = N3.frac (407782917749) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631131670994 : Int) * 549755813888 = (815565835497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082E0AtanPositive.lo) = q11EdgeS002G039082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631131670996 : Int) * 274877906944 = (407782917749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082E0AtanPositive.hi) = q11EdgeS002G039082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082E0 : EV := ⟨⟨((7428460863 : Rat) / 1099511627776), ((1857115309 : Rat) / 274877906944)⟩, ⟨((1919761837193 : Rat) / 2199023255552), ((29996278711 : Rat) / 34359738368)⟩, ⟨((815565835497 : Rat) / 549755813888), ((407782917749 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G039082E0AtU_exact : edge q11EdgeS002G039082E0U q11EdgeS002G039082Y = q11EdgeS002G039082E0 := by
  refine q11Edge082_exact q11EdgeS002G039082E0U q11EdgeS002G039082Y q11EdgeS002G039082E0LogArgument q11EdgeS002G039082E0AtanArgument q11EdgeS002G039082E0LogValue q11EdgeS002G039082E0AtanValue q11EdgeS002G039082E0
    q11EdgeS002G039082E0LogArgument_exact q11EdgeS002G039082E0AtanArgument_exact q11EdgeS002G039082E0LogValue_exact q11EdgeS002G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E0U = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (3006413892429597038281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006413892429597038281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082E0LogValue.lo = N3.frac (1919761837193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082E0LogValue.hi = N3.frac (29996278711) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1919761837193 : Int) * (2199023255552 : Int) = (1919761837193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) = N3.frac (1919761837193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (29996278711 : Int) * (34359738368 : Int) = (29996278711 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) = N3.frac (29996278711) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082E0AtanValue.lo = N3.frac (815565835497) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082E0AtanValue.hi = N3.frac (407782917749) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1919761837193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279261418359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-279261418359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006413892429597038281 : Int) * (-279261418359 : Int) * (2772000690166519267109308989440000 : Int) = (-839575407774091321461177679200879 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (-839575407774091321461177679200879) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (815565835497 : Int) * (2165625539192593177429147648 : Int) = (670549569209905149943828125 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.lo) = N3.frac (670549569209905149943828125) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-839575407774091321461177679200879 : Int) * 2165625539192593177429147648 + (670549569209905149943828125 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (18728040814587270466922320799121 : Int) * 2772000690166519267109308989440000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.lo)) = N3.frac (18728040814587270466922320799121) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((29996278711 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-4363459657 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-4363459657) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43312510783851863548582952960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3006413892429597038281 : Int) * (-4363459657 : Int) * (43312510783851863548582952960000 : Int) = (-13118365731860884389305828129617 : Int) * 1260559970508674845000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (-13118365731860884389305828129617) (43312510783851863548582952960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (407782917749 : Int) * (1082812769596296588714573824 : Int) = (335274784605363669662265625 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.hi) = N3.frac (335274784605363669662265625) (1082812769596296588714573824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43312510783851863548582952960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43312510783851863548582952960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13118365731860884389305828129617 : Int) * 1082812769596296588714573824 + (335274784605363669662265625 : Int) * 43312510783851863548582952960000) * (43312510783851863548582952960000 : Int) = (292625652353662397184796870383 : Int) * 43312510783851863548582952960000 * 1082812769596296588714573824 := rfl
  have hBridge77 : ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.hi)) = N3.frac (292625652353662397184796870383) (43312510783851863548582952960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7428460863 : Int) * 2772000690166519267109308989440000 ≤ (18728040814587270466922320799121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1991237428037587535760071533264896 rfl
  have hInt80 : (18728040814587270466922320799121 : Int) * 1099511627776 < ((7428460863 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780763262128931731349237456175103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.lo))) = N3.frac (7428460863) 1099511627776 := root129_rdn_cert (7428460863 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43312510783851863548582952960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7428461236 : Int)-1) * 43312510783851863548582952960000 < (292625652353662397184796870383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26195610660241589534308958207 rfl
  have hInt84 : (292625652353662397184796870383 : Int) * 1099511627776 ≤ (7428461236 : Int) * 43312510783851863548582952960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43286315173191621959048644001792 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.hi))) = N3.frac (7428461236) 1099511627776 := root129_rup_cert (7428461236 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082E0.g.lo = N3.frac (7428460863) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7428460863 : Int) * 1099511627776 = (7428460863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.lo))) = q11EdgeS002G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082E0.g.hi = N3.frac (1857115309) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7428461236 : Int) * 274877906944 = (1857115309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E0AtanValue.hi))) = q11EdgeS002G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082E0.l.lo = N3.frac (1919761837193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1919761837193 : Int) * 2199023255552 = (1919761837193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.lo) = q11EdgeS002G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082E0.l.hi = N3.frac (29996278711) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (29996278711 : Int) * 34359738368 = (29996278711 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E0LogValue.hi) = q11EdgeS002G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082E0.a.lo = N3.frac (815565835497) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815565835497 : Int) * 549755813888 = (815565835497 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082E0AtanValue.lo = q11EdgeS002G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082E0.a.hi = N3.frac (407782917749) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407782917749 : Int) * 274877906944 = (407782917749 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G039082E0AtanValue.hi = q11EdgeS002G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082E0_exact : edge (q11EdgeS002G039082X) q11EdgeS002G039082Y = q11EdgeS002G039082E0 := by
  rw [q11EdgeS002G039082E0U_exact]
  exact q11EdgeS002G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
