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
def q11EdgeS002G039082F03U : Rat := ((7418373789209958995781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082F03LogArgument : Rat := ((55101491603118002336507771748327365975799961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082F03AtanArgument : Rat := ((7418373789209958995781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082F03U_exact : q11EdgeS002G039082X + frequencyEdge 3 = q11EdgeS002G039082F03U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 2 + (7 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (7418373789209958995781 : Int) * 1260559970508674845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G039082X + frequencyEdge 3) = N3.frac (7418373789209958995781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082F03U = N3.frac (7418373789209958995781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7418373789209958995781 : Int) * 1260559970508674845000 = (7418373789209958995781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X + frequencyEdge 3) = q11EdgeS002G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082F03LogArgument_exact : q11EdgeS002G039082F03U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082F03LogArgument := by
  have hBridge1 : q11EdgeS002G039082F03U = N3.frac (7418373789209958995781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7418373789209958995781 : Int) * (7418373789209958995781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (55032269676437325143177146748327365975799961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082F03U * q11EdgeS002G039082F03U) = N3.frac (55032269676437325143177146748327365975799961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03U ^ 2) = (q11EdgeS002G039082F03U * q11EdgeS002G039082F03U) := pow_two q11EdgeS002G039082F03U
  have hBridge8 : (q11EdgeS002G039082F03U ^ 2) = N3.frac (55032269676437325143177146748327365975799961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55032269676437325143177146748327365975799961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082F03U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082F03LogArgument = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 = (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082F03U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082F03AtanArgument_exact : q11EdgeS002G039082F03U / q11EdgeS002G039082Y = q11EdgeS002G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G039082F03U = N3.frac (7418373789209958995781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7418373789209958995781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (7418373789209958995781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082F03U / q11EdgeS002G039082Y) = N3.frac (7418373789209958995781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082F03AtanArgument = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7418373789209958995781 : Int) * 263100601825000000000 = (7418373789209958995781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082F03U / q11EdgeS002G039082Y) = q11EdgeS002G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082F03LogK : Int := 5
def q11EdgeS002G039082F03LogDown : Rat := ((595739208795 : Rat) / 549755813888)
def q11EdgeS002G039082F03LogUp : Rat := ((1191478417591 : Rat) / 1099511627776)
def q11EdgeS002G039082F03LogY : Rat := ((45983394907 : Rat) / 1145495022683)
theorem q11EdgeS002G039082F03LogK_exact : logRed q11EdgeS002G039082F03LogArgument = q11EdgeS002G039082F03LogK := by
  have hBridge1 : q11EdgeS002G039082F03LogArgument = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (433414467081320212132892870662627336225641 : Int) * 55101491603118002336507771748327365975799961 + (-15029333980025213885835347565264881167921175 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082F03LogArgument.num = (55101491603118002336507771748327365975799961 : Int) ∧ q11EdgeS002G039082F03LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (433414467081320212132892870662627336225641) (-15029333980025213885835347565264881167921175) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55101491603118002336507771748327365975799961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55101491603118002336507771748327365975799961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55101491603118002336507771748327365975799961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55101491603118002336507771748327365975799961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082F03LogArgument / pow2z (5 : Int)) = N3.frac (55101491603118002336507771748327365975799961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50848366055962598238869100733944768800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50848366055962598238869100733944768799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55101491603118002336507771748327365975799961 : Int) * 3 ≤ (4 : Int) * 50848366055962598238869100733944768800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38088989414496385945953087690796977272600117 rfl
  have hBridge42 : (q11EdgeS002G039082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50848366055962598238869100733944768800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50848366055962598238869100733944768799999999 rfl
  have hInt45 : (2 : Int) * 50848366055962598238869100733944768800000000 ≤ (55101491603118002336507771748327365975799961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63607742697428810531785113777092560327399883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55101491603118002336507771748327365975799961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G039082F03LogDown_exact : rdn (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK) = q11EdgeS002G039082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogArgument = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55101491603118002336507771748327365975799961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK) = N3.frac (55101491603118002336507771748327365975799961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50848366055962598238869100733944768800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191478417590 : Int) * 50848366055962598238869100733944768800000000 ≤ (55101491603118002336507771748327365975799961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34484572150354452651266841095890550867316736 rfl
  have hInt18 : (55101491603118002336507771748327365975799961 : Int) * 1099511627776 < ((1191478417590 : Int)+1) * 50848366055962598238869100733944768800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16363793905608145587602259638054217932683263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK)) = N3.frac (1191478417590) 1099511627776 := root129_rdn_cert (1191478417590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F03LogDown = N3.frac (595739208795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191478417590 : Int) * 549755813888 = (595739208795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK)) = q11EdgeS002G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F03LogUp_exact : rup (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK) = q11EdgeS002G039082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogArgument = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55101491603118002336507771748327365975799961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (55101491603118002336507771748327365975799961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK) = N3.frac (55101491603118002336507771748327365975799961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50848366055962598238869100733944768800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191478417591 : Int)-1) * 50848366055962598238869100733944768800000000 < (55101491603118002336507771748327365975799961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34484572150354452651266841095890550867316735 rfl
  have hInt18 : (55101491603118002336507771748327365975799961 : Int) * 1099511627776 ≤ (1191478417591 : Int) * 50848366055962598238869100733944768800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16363793905608145587602259638054217932683264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK)) = N3.frac (1191478417591) 1099511627776 := root129_rup_cert (1191478417591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F03LogUp = N3.frac (1191478417591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191478417591 : Int) * 1099511627776 = (1191478417591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082F03LogArgument / pow2z q11EdgeS002G039082F03LogK)) = q11EdgeS002G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F03LogY_exact : logCoordinate q11EdgeS002G039082F03LogDown = q11EdgeS002G039082F03LogY := by
  have hBridge1 : q11EdgeS002G039082F03LogDown = N3.frac (595739208795) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((595739208795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45983394907 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082F03LogDown - (1 : Rat)) = N3.frac (45983394907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((595739208795 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1145495022683 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082F03LogDown + (1 : Rat)) = N3.frac (1145495022683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45983394907 : Int) * 549755813888 * (1145495022683 : Int) = (45983394907 : Int) * 549755813888 * (1145495022683 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082F03LogDown - (1 : Rat)) / (q11EdgeS002G039082F03LogDown + (1 : Rat))) = N3.frac (45983394907) (1145495022683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082F03LogDown = ((q11EdgeS002G039082F03LogDown - (1 : Rat)) / (q11EdgeS002G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082F03LogDown = N3.frac (45983394907) (1145495022683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt23 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45983394907 : Int) * 1145495022683 = (45983394907 : Int) * 1145495022683 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082F03LogDown = q11EdgeS002G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082F03LogH0 : Rat := ((13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252 : Rat) / 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785)
def q11EdgeS002G039082F03LogH1 : Rat := ((3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483 : Rat) / 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065)
def q11EdgeS002G039082F03LogH2 : Rat := ((1567446403383578868023751296866512976301638580555807579586653225869877848672 : Rat) / 7828210183791520255439291839962253365720988184518441817084693295582490845585)
def q11EdgeS002G039082F03LogH3 : Rat := ((170668243149965954452247587832362632762664113181439 : Rat) / 1193180261938525986917783156494293343294919510282853)
def q11EdgeS002G039082F03LogH4 : Rat := ((14452777570371351551551220 : Rat) / 129903725852161141767330411)
def q11EdgeS002G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F03LogP1 : Rat := ((2114472607173113538649 : Rat) / 1312158846991526684518489)
def q11EdgeS002G039082F03LogP2 : Rat := ((4470994406485464119778260873149578816745201 : Rat) / 1721760839738132737255098349919615213989782843121)
def q11EdgeS002G039082F03LogP3 : Rat := ((9453795199337726687939083739530622950569184512059699041698773449 : Rat) / 2259223718265951011670791295804402125749202939254961563372205857310964169)
def q11EdgeS002G039082F03LogP4 : Rat := ((19989790982824307563920312060112966601724937654351299711913066120059840423079356530401 : Rat) / 2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641)
def q11EdgeS002G039082F03LogP5 : Rat := ((42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249 : Rat) / 3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449)
def q11EdgeS002G039082F03LogP6 : Rat := ((89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601 : Rat) / 5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561)
theorem q11EdgeS002G039082F03LogH6_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 6 0 = q11EdgeS002G039082F03LogH6 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082F03LogH5_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 5 1 = q11EdgeS002G039082F03LogH5 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1312158846991526684518489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH6)) = q11EdgeS002G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 5 0 q11EdgeS002G039082F03LogH6 q11EdgeS002G039082F03LogH5 q11EdgeS002G039082F03LogH6_exact hBridge32
theorem q11EdgeS002G039082F03LogH4_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 4 2 = q11EdgeS002G039082F03LogH4 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH4 = N3.frac (14452777570371351551551220) (129903725852161141767330411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14433747316906793529703379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (1 : Int) * (14433747316906793529703379 : Int) = (2114472607173113538649 : Int) * 1312158846991526684518489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH5) = N3.frac (2114472607173113538649) (14433747316906793529703379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14433747316906793529703379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129903725852161141767330411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14433747316906793529703379 + (2114472607173113538649 : Int) * 9) * (129903725852161141767330411 : Int) = (14452777570371351551551220 : Int) * 9 * 14433747316906793529703379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH5)) = N3.frac (14452777570371351551551220) (129903725852161141767330411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129903725852161141767330411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129903725852161141767330411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14452777570371351551551220 : Int) * 129903725852161141767330411 = (14452777570371351551551220 : Int) * 129903725852161141767330411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH5)) = q11EdgeS002G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 4 1 q11EdgeS002G039082F03LogH5 q11EdgeS002G039082F03LogH4 q11EdgeS002G039082F03LogH5_exact hBridge32
theorem q11EdgeS002G039082F03LogH3_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 3 3 = q11EdgeS002G039082F03LogH3 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH3 = N3.frac (170668243149965954452247587832362632762664113181439) (1193180261938525986917783156494293343294919510282853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH4 = N3.frac (14452777570371351551551220) (129903725852161141767330411) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129903725852161141767330411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170454323134075140988254736642041906184988501468979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (14452777570371351551551220 : Int) * (170454323134075140988254736642041906184988501468979 : Int) = (30560002270116209141835884331532368239373101780 : Int) * 1312158846991526684518489 * 129903725852161141767330411 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH4) = N3.frac (30560002270116209141835884331532368239373101780) (170454323134075140988254736642041906184988501468979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170454323134075140988254736642041906184988501468979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1193180261938525986917783156494293343294919510282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170454323134075140988254736642041906184988501468979 + (30560002270116209141835884331532368239373101780 : Int) * 7) * (1193180261938525986917783156494293343294919510282853 : Int) = (170668243149965954452247587832362632762664113181439 : Int) * 7 * 170454323134075140988254736642041906184988501468979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH4)) = N3.frac (170668243149965954452247587832362632762664113181439) (1193180261938525986917783156494293343294919510282853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1193180261938525986917783156494293343294919510282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1193180261938525986917783156494293343294919510282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170668243149965954452247587832362632762664113181439 : Int) * 1193180261938525986917783156494293343294919510282853 = (170668243149965954452247587832362632762664113181439 : Int) * 1193180261938525986917783156494293343294919510282853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH4)) = q11EdgeS002G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 3 2 q11EdgeS002G039082F03LogH4 q11EdgeS002G039082F03LogH3 q11EdgeS002G039082F03LogH4_exact hBridge32
theorem q11EdgeS002G039082F03LogH2_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 2 4 = q11EdgeS002G039082F03LogH2 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH2 = N3.frac (1567446403383578868023751296866512976301638580555807579586653225869877848672) (7828210183791520255439291839962253365720988184518441817084693295582490845585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH3 = N3.frac (170668243149965954452247587832362632762664113181439) (1193180261938525986917783156494293343294919510282853) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1193180261938525986917783156494293343294919510282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1565642036758304051087858367992450673144197636903688363416938659116498169117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (170668243149965954452247587832362632762664113181439 : Int) * (1565642036758304051087858367992450673144197636903688363416938659116498169117 : Int) = (360873325054963387178585774812460631488188730423843233942913350675935911 : Int) * 1312158846991526684518489 * 1193180261938525986917783156494293343294919510282853 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH3) = N3.frac (360873325054963387178585774812460631488188730423843233942913350675935911) (1565642036758304051087858367992450673144197636903688363416938659116498169117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1565642036758304051087858367992450673144197636903688363416938659116498169117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7828210183791520255439291839962253365720988184518441817084693295582490845585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1565642036758304051087858367992450673144197636903688363416938659116498169117 + (360873325054963387178585774812460631488188730423843233942913350675935911 : Int) * 5) * (7828210183791520255439291839962253365720988184518441817084693295582490845585 : Int) = (1567446403383578868023751296866512976301638580555807579586653225869877848672 : Int) * 5 * 1565642036758304051087858367992450673144197636903688363416938659116498169117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH3)) = N3.frac (1567446403383578868023751296866512976301638580555807579586653225869877848672) (7828210183791520255439291839962253365720988184518441817084693295582490845585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7828210183791520255439291839962253365720988184518441817084693295582490845585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7828210183791520255439291839962253365720988184518441817084693295582490845585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1567446403383578868023751296866512976301638580555807579586653225869877848672 : Int) * 7828210183791520255439291839962253365720988184518441817084693295582490845585 = (1567446403383578868023751296866512976301638580555807579586653225869877848672 : Int) * 7828210183791520255439291839962253365720988184518441817084693295582490845585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH3)) = q11EdgeS002G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 2 3 q11EdgeS002G039082F03LogH3 q11EdgeS002G039082F03LogH2 q11EdgeS002G039082F03LogH3_exact hBridge32
theorem q11EdgeS002G039082F03LogH1_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 1 5 = q11EdgeS002G039082F03LogH1 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH1 = N3.frac (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483) (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH2 = N3.frac (1567446403383578868023751296866512976301638580555807579586653225869877848672) (7828210183791520255439291839962253365720988184518441817084693295582490845585) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7828210183791520255439291839962253365720988184518441817084693295582490845585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (1567446403383578868023751296866512976301638580555807579586653225869877848672 : Int) * (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) = (3314322483166595823592669567346535964379919914516471693296027924240221694114220953504989245324128 : Int) * 1312158846991526684518489 * 7828210183791520255439291839962253365720988184518441817084693295582490845585 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH2) = N3.frac (3314322483166595823592669567346535964379919914516471693296027924240221694114220953504989245324128) (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 + (3314322483166595823592669567346535964379919914516471693296027924240221694114220953504989245324128 : Int) * 3) * (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) = (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483 : Int) * 3 * 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH2)) = N3.frac (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483) (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483 : Int) * 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 = (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483 : Int) * 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH2)) = q11EdgeS002G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 1 4 q11EdgeS002G039082F03LogH2 q11EdgeS002G039082F03LogH1 q11EdgeS002G039082F03LogH2_exact hBridge32
theorem q11EdgeS002G039082F03LogH0_exact : hsum (q11EdgeS002G039082F03LogY ^ 2) 0 6 = q11EdgeS002G039082F03LogH0 := by
  have hBridge1 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt2 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge6 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge8 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F03LogH0 = N3.frac (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252) (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F03LogH1 = N3.frac (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483) (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065) := rfl
  have hInt19 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2114472607173113538649 : Int) * (3427266072073569399894100636220854071641900775204087521547314172437293873551694998829012051304164483 : Int) * (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) = (7246860226893356342417818772070219063626729013212077103478433938065691913106349796950905330434780611811747430082473603467 : Int) * 1312158846991526684518489 * 10271855248771208412211523899960522607032562565868713149562054433539160955572742333626521186176521065 := rfl
  have hBridge23 : ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH1) = N3.frac (7246860226893356342417818772070219063626729013212077103478433938065691913106349796950905330434780611811747430082473603467) (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 + (7246860226893356342417818772070219063626729013212077103478433938065691913106349796950905330434780611811747430082473603467 : Int) * 1) * (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) = (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252 : Int) * 1 * 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH1)) = N3.frac (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252) (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252 : Int) * 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 = (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252 : Int) * 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F03LogY ^ 2) * q11EdgeS002G039082F03LogH1)) = q11EdgeS002G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 0 5 q11EdgeS002G039082F03LogH1 q11EdgeS002G039082F03LogH0 q11EdgeS002G039082F03LogH1_exact hBridge32
theorem q11EdgeS002G039082F03LogP0_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F03LogP0 := by
  have hBridge1 : q11EdgeS002G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082F03LogP1_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F03LogP1 := by
  have hBridge1 : q11EdgeS002G039082F03LogP1 = N3.frac (2114472607173113538649) (1312158846991526684518489) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2114472607173113538649 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP0 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2114472607173113538649 : Int) * 1312158846991526684518489 = (2114472607173113538649 : Int) * 1312158846991526684518489 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP0 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 0 q11EdgeS002G039082F03LogP0 q11EdgeS002G039082F03LogP1 q11EdgeS002G039082F03LogP0_exact hBridge19
theorem q11EdgeS002G039082F03LogP2_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F03LogP2 := by
  have hBridge1 : q11EdgeS002G039082F03LogP2 = N3.frac (4470994406485464119778260873149578816745201) (1721760839738132737255098349919615213989782843121) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP1 = N3.frac (2114472607173113538649) (1312158846991526684518489) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1721760839738132737255098349919615213989782843121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2114472607173113538649 : Int) * (2114472607173113538649 : Int) * (1721760839738132737255098349919615213989782843121 : Int) = (4470994406485464119778260873149578816745201 : Int) * 1312158846991526684518489 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP1 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (4470994406485464119778260873149578816745201) (1721760839738132737255098349919615213989782843121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1721760839738132737255098349919615213989782843121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1721760839738132737255098349919615213989782843121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4470994406485464119778260873149578816745201 : Int) * 1721760839738132737255098349919615213989782843121 = (4470994406485464119778260873149578816745201 : Int) * 1721760839738132737255098349919615213989782843121 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP1 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 1 q11EdgeS002G039082F03LogP1 q11EdgeS002G039082F03LogP2 q11EdgeS002G039082F03LogP1_exact hBridge19
theorem q11EdgeS002G039082F03LogP3_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F03LogP3 := by
  have hBridge1 : q11EdgeS002G039082F03LogP3 = N3.frac (9453795199337726687939083739530622950569184512059699041698773449) (2259223718265951011670791295804402125749202939254961563372205857310964169) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP2 = N3.frac (4470994406485464119778260873149578816745201) (1721760839738132737255098349919615213989782843121) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (1721760839738132737255098349919615213989782843121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2259223718265951011670791295804402125749202939254961563372205857310964169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4470994406485464119778260873149578816745201 : Int) * (2114472607173113538649 : Int) * (2259223718265951011670791295804402125749202939254961563372205857310964169 : Int) = (9453795199337726687939083739530622950569184512059699041698773449 : Int) * 1721760839738132737255098349919615213989782843121 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP2 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (9453795199337726687939083739530622950569184512059699041698773449) (2259223718265951011670791295804402125749202939254961563372205857310964169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2259223718265951011670791295804402125749202939254961563372205857310964169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259223718265951011670791295804402125749202939254961563372205857310964169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9453795199337726687939083739530622950569184512059699041698773449 : Int) * 2259223718265951011670791295804402125749202939254961563372205857310964169 = (9453795199337726687939083739530622950569184512059699041698773449 : Int) * 2259223718265951011670791295804402125749202939254961563372205857310964169 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP2 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 2 q11EdgeS002G039082F03LogP2 q11EdgeS002G039082F03LogP3 q11EdgeS002G039082F03LogP2_exact hBridge19
theorem q11EdgeS002G039082F03LogP4_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F03LogP4 := by
  have hBridge1 : q11EdgeS002G039082F03LogP4 = N3.frac (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401) (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP3 = N3.frac (9453795199337726687939083739530622950569184512059699041698773449) (2259223718265951011670791295804402125749202939254961563372205857310964169) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (2259223718265951011670791295804402125749202939254961563372205857310964169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9453795199337726687939083739530622950569184512059699041698773449 : Int) * (2114472607173113538649 : Int) * (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 : Int) = (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401 : Int) * 2259223718265951011670791295804402125749202939254961563372205857310964169 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP3 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401) (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401 : Int) * 2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 = (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401 : Int) * 2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP3 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 3 q11EdgeS002G039082F03LogP3 q11EdgeS002G039082F03LogP4 q11EdgeS002G039082F03LogP3_exact hBridge19
theorem q11EdgeS002G039082F03LogP5_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F03LogP5 := by
  have hBridge1 : q11EdgeS002G039082F03LogP5 = N3.frac (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249) (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP4 = N3.frac (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401) (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19989790982824307563920312060112966601724937654351299711913066120059840423079356530401 : Int) * (2114472607173113538649 : Int) * (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 : Int) = (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249 : Int) * 2964460389255760003524249321777928602318199874709585324548933458452860304638598076082690097020641 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP4 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249) (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249 : Int) * 3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 = (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249 : Int) * 3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP4 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 4 q11EdgeS002G039082F03LogP4 q11EdgeS002G039082F03LogP5 q11EdgeS002G039082F03LogP4_exact hBridge19
theorem q11EdgeS002G039082F03LogP6_exact : (q11EdgeS002G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F03LogP6 := by
  have hBridge1 : q11EdgeS002G039082F03LogP6 = N3.frac (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601) (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561) := rfl
  have hBridge2 : q11EdgeS002G039082F03LogP5 = N3.frac (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249) (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449) := rfl
  have hBridge3 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hInt4 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge8 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge10 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge9.trans hBridge8
  have hInt11 : (3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42267865456298109291542988844643987184627766474022413780380829001947950912895661629992997923726624056968249 : Int) * (2114472607173113538649 : Int) * (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 : Int) = (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601 : Int) * 3889842926317890426222487970039466455167245110440909922306035732077660095870259606683786893561043832308838355998579131449 * 1312158846991526684518489 := rfl
  have hBridge15 : (q11EdgeS002G039082F03LogP5 * (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601) (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601 : Int) * 5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 = (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601 : Int) * 5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 := rfl
  have hBridge19 : (q11EdgeS002G039082F03LogP5 * (q11EdgeS002G039082F03LogY ^ 2)) = q11EdgeS002G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03LogY ^ 2) 5 q11EdgeS002G039082F03LogP5 q11EdgeS002G039082F03LogP6 q11EdgeS002G039082F03LogP5_exact hBridge19
def q11EdgeS002G039082F03LogPositive : QI := ⟨((974734842645 : Rat) / 274877906944), ((3898939370581 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082F03LogPositive_exact : logPos q11EdgeS002G039082F03LogArgument q11EdgeS002G039082F03LogK = q11EdgeS002G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082F03LogArgument q11EdgeS002G039082F03LogK q11EdgeS002G039082F03LogDown q11EdgeS002G039082F03LogUp q11EdgeS002G039082F03LogY q11EdgeS002G039082F03LogH0 q11EdgeS002G039082F03LogP6 q11EdgeS002G039082F03LogPositive
    q11EdgeS002G039082F03LogDown_exact q11EdgeS002G039082F03LogUp_exact q11EdgeS002G039082F03LogY_exact q11EdgeS002G039082F03LogH0_exact q11EdgeS002G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03LogDown = N3.frac (595739208795) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082F03LogUp = N3.frac (1191478417591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F03LogY = N3.frac (45983394907) (1145495022683) := rfl
  have hBridge7 : q11EdgeS002G039082F03LogH0 = N3.frac (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252) (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785) := rfl
  have hBridge8 : q11EdgeS002G039082F03LogP6 = N3.frac (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601) (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (595739208795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595739208794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1145495022683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145495022682 rfl
  have hInt15 : (0 : Int) * 1145495022683 ≤ (45983394907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45983394907 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45983394907 : Int) * (13485552599918383683203338634958821486218131036690964957893892245587157924103555886956272491519451659561936650965159164074252 : Int) * (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) = (620111490741167612873884303232161804084084977403633948177733474132139310911828144312854928218239754133733055647047936539736336786634564 : Int) * 1145495022683 * 13478305739691490326860920816186751267154504307677752880790413811649092232190449537159321586189016878950124903535076690470785 := rfl
  have hBridge21 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0) = N3.frac (620111490741167612873884303232161804084084977403633948177733474132139310911828144312854928218239754133733055647047936539736336786634564) (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (620111490741167612873884303232161804084084977403633948177733474132139310911828144312854928218239754133733055647047936539736336786634564 : Int) * (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) = (1240222981482335225747768606464323608168169954807267896355466948264278621823656288625709856436479508267466111294095873079472673573269128 : Int) * 1 * 15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) = N3.frac (1240222981482335225747768606464323608168169954807267896355466948264278621823656288625709856436479508267466111294095873079472673573269128) (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5846711762727522768506109441125767482306658943808088076245717463005317678107470485012083365146113424430212815724775558557179293112499192109979933978098105163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45983394907 : Int) * (89374243671021047483139421438213442777356716433044890592813802535032318684465896262407081663616041108714995667051409151027355601 : Int) * (5846711762727522768506109441125767482306658943808088076245717463005317678107470485012083365146113424430212815724775558557179293112499192109979933978098105163 : Int) = (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 1145495022683 * 5104091809175429190856222947227235710632758169634293047486936448311985841096378117253186204646978593902895578091039385347062113134574380401860561 := rfl
  have hBridge31 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) = N3.frac (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107) (5846711762727522768506109441125767482306658943808088076245717463005317678107470485012083365146113424430212815724775558557179293112499192109979933978098105163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1145495022683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45983394907 : Int) * (45983394907 : Int) * (1312158846991526684518489 : Int) = (2114472607173113538649 : Int) * 1145495022683 * 1145495022683 := rfl
  have hBridge36 : (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) = N3.frac (2114472607173113538649) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082F03LogY ^ 2) = (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogY) := pow_two q11EdgeS002G039082F03LogY
  have hBridge38 : (q11EdgeS002G039082F03LogY ^ 2) = N3.frac (2114472607173113538649) (1312158846991526684518489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1312158846991526684518489 - (2114472607173113538649 : Int) * 1) * (1312158846991526684518489 : Int) = (1310044374384353570979840 : Int) * 1 * 1312158846991526684518489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2)) = N3.frac (1310044374384353570979840) (1312158846991526684518489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5846711762727522768506109441125767482306658943808088076245717463005317678107470485012083365146113424430212815724775558557179293112499192109979933978098105163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1312158846991526684518489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5837290104753208925281260369395032949205431339839515984705164792252829665032553519377822941960501806285523171602298883327914276551965901584235318274718433280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1310044374384353570979840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 1312158846991526684518489 * (5837290104753208925281260369395032949205431339839515984705164792252829665032553519377822941960501806285523171602298883327914276551965901584235318274718433280 : Int) = (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 5846711762727522768506109441125767482306658943808088076245717463005317678107470485012083365146113424430212815724775558557179293112499192109979933978098105163 * (1310044374384353570979840 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))) = N3.frac (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107) (5837290104753208925281260369395032949205431339839515984705164792252829665032553519377822941960501806285523171602298883327914276551965901584235318274718433280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5837290104753208925281260369395032949205431339839515984705164792252829665032553519377822941960501806285523171602298883327914276551965901584235318274718433280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * (2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 : Int) = (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 1 * 5837290104753208925281260369395032949205431339839515984705164792252829665032553519377822941960501806285523171602298883327914276551965901584235318274718433280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2)))) = N3.frac (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107) (2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G039082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G039082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G039082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1191478417591 : Int) * 549755813888 - (595739208795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191478417590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (595739208795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1191478417590 : Int) = (1 : Int) * 1099511627776 * (595739208795 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) / q11EdgeS002G039082F03LogDown) = N3.frac (1) (1191478417590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1240222981482335225747768606464323608168169954807267896355466948264278621823656288625709856436479508267466111294095873079472673573269128 : Int) * 2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 - (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155) * (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) = (54158237995770784871214897309821873754070125094767405164337592485112111124042292954765076376349922868782688566622351241190102739713142854617075189398626877267 : Int) * 15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 * 2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) = N3.frac (54158237995770784871214897309821873754070125094767405164337592485112111124042292954765076376349922868782688566622351241190102739713142854617075189398626877267) (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54158237995770784871214897309821873754070125094767405164337592485112111124042292954765076376349922868782688566622351241190102739713142854617075189398626877267 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) * (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Int) = (45600541466100884489560227381983465788708090070421476543699337366212088292236745506462229595584916226524536818656226891423678859726479337855249266848123160726389866274920903 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogK : Rat) * L2.lo)) = N3.frac (45600541466100884489560227381983465788708090070421476543699337366212088292236745506462229595584916226524536818656226891423678859726479337855249266848123160726389866274920903) (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1240222981482335225747768606464323608168169954807267896355466948264278621823656288625709856436479508267466111294095873079472673573269128 : Int) * 2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 + (4109731141239006218325998440132870639787240769349519628587966418288708812075670034207960134531454951921987765070818835262524497360701324107 : Int) * 15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155) * (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) = (54158237995770786769910684562242746620681404436153640746042827924590179531682778204148547555309478672860270720154539029148450202431444745903392970042638614701 : Int) * 15439332139016312805389625574524109516333227904788948747235483664143933396149358095344283931756479429278443191600595860436976433523816155 * 2918645052376604462640630184697516474602715669919757992352582396126414832516276759688911470980250903142761585801149441663957138275982950792117659137359216640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) = N3.frac (54158237995770786769910684562242746620681404436153640746042827924590179531682778204148547555309478672860270720154539029148450202431444745903392970042638614701) (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191478417590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54158237995770786769910684562242746620681404436153640746042827924590179531682778204148547555309478672860270720154539029148450202431444745903392970042638614701 : Int) * 1191478417590 + (1 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) * (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) = (54158237996336644276975489162645131298059676531182322061790524024017136952467763307280397840970462560625026986691905714039914062610130988472843708584219132077 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 * 1191478417590 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) / q11EdgeS002G039082F03LogDown)) = N3.frac (54158237996336644276975489162645131298059676531182322061790524024017136952467763307280397840970462560625026986691905714039914062610130988472843708584219132077) (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54158237996336644276975489162645131298059676531182322061790524024017136952467763307280397840970462560625026986691905714039914062610130988472843708584219132077 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840) * (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Int) = (45600541466111677401263940358216342293574489440610009342955072155825093859970370976052251312583528427247861235180193571301526549440859902334650645744728701249440096230663737 : Int) * 674207007098995630869985572665126305633227319751464096233446533505201826311259931488138549796437958625977926320065521024374098941752061632979179260729979043840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) / q11EdgeS002G039082F03LogDown)) + ((q11EdgeS002G039082F03LogK : Rat) * L2.hi)) = N3.frac (45600541466111677401263940358216342293574489440610009342955072155825093859970370976052251312583528427247861235180193571301526549440859902334650645744728701249440096230663737) (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898939370580 : Int) * 12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 ≤ (45600541466100884489560227381983465788708090070421476543699337366212088292236745506462229595584916226524536818656226891423678859726479337855249266848123160726389866274920903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262373554369530887908184855098561018064068408403705862450174406227969457447003965482552788995639306698762402502137633332149821315888587823060287839252427929247583177801728 rfl
  have hInt114 : (45600541466100884489560227381983465788708090070421476543699337366212088292236745506462229595584916226524536818656226891423678859726479337855249266848123160726389866274920903 : Int) * 1099511627776 < ((3898939370580 : Int)+1) * 12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12597104577859237095909594164545724291407583045596082350010277358931672310269593238499582026152484598978611985621670674780454299734985390467100449403064372070752416822198271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogK : Rat) * L2.lo))) = N3.frac (3898939370580) 1099511627776 := root129_rdn_cert (3898939370580 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898939370581 : Int)-1) * 12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 < (45600541466111677401263940358216342293574489440610009342955072155825093859970370976052251312583528427247861235180193571301526549440859902334650645744728701249440096230663737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12129305470161626808811831167538917942158974527242505692798823284777532696304169389817062739271713129090798311380755794591696787600224720488752949318541215179167433765158911 rfl
  have hInt118 : (45600541466111677401263940358216342293574489440610009342955072155825093859970370976052251312583528427247861235180193571301526549440859902334650645744728701249440096230663737 : Int) * 1099511627776 ≤ (3898939370581 : Int) * 12859478132228767983817779019644285309471651453999788212460451765159641767716597203982134815148123905677374388123808308112604121050873978290160737242316800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730172662067141175005947852105367367312676926757282519661628480382109071412427814165072075876410776586576076743052513520907333450649257801407787923775584820832566234841088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) / q11EdgeS002G039082F03LogDown)) + ((q11EdgeS002G039082F03LogK : Rat) * L2.hi))) = N3.frac (3898939370581) 1099511627776 := root129_rup_cert (3898939370581 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082F03LogPositive.lo = N3.frac (974734842645) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G039082F03LogPositive.hi = N3.frac (3898939370581) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898939370580 : Int) * 274877906944 = (974734842645 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogK : Rat) * L2.lo))) = q11EdgeS002G039082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898939370581 : Int) * 1099511627776 = (3898939370581 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F03LogY * q11EdgeS002G039082F03LogP6) / ((1 : Rat) - (q11EdgeS002G039082F03LogY ^ 2))))) + ((q11EdgeS002G039082F03LogUp - q11EdgeS002G039082F03LogDown) / q11EdgeS002G039082F03LogDown)) + ((q11EdgeS002G039082F03LogK : Rat) * L2.hi))) = q11EdgeS002G039082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082F03LogValue : QI := ⟨((974734842645 : Rat) / 274877906944), ((3898939370581 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082F03LogValue_exact : logI q11EdgeS002G039082F03LogArgument = q11EdgeS002G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082F03LogArgument q11EdgeS002G039082F03LogK q11EdgeS002G039082F03LogPositive q11EdgeS002G039082F03LogValue q11EdgeS002G039082F03LogK_exact q11EdgeS002G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03LogArgument = N3.frac (55101491603118002336507771748327365975799961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (55101491603118002336507771748327365975799961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55101491603118002336507771748327365975799960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F03LogPositive.lo = N3.frac (974734842645) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G039082F03LogPositive.hi = N3.frac (3898939370581) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082F03LogValue.lo = N3.frac (974734842645) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G039082F03LogValue.hi = N3.frac (3898939370581) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (974734842645 : Int) * 274877906944 = (974734842645 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G039082F03LogPositive.lo = q11EdgeS002G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3898939370581 : Int) * 1099511627776 = (3898939370581 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082F03LogPositive.hi = q11EdgeS002G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082F03AtanMagnitude : Rat := ((7418373789209958995781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082F03AtanReduced : Rat := ((263100601825000000000 : Rat) / 7418373789209958995781)
def q11EdgeS002G039082F03AtanRatio : Rat := ((263100601825000000000 : Rat) / 7418373789209958995781)
def q11EdgeS002G039082F03AtanDown : Rat := ((9748840487 : Rat) / 274877906944)
def q11EdgeS002G039082F03AtanUp : Rat := ((38995361949 : Rat) / 1099511627776)
def q11EdgeS002G039082F03AtanIndex : Nat := 0
theorem q11EdgeS002G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082F03AtanArgument = q11EdgeS002G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082F03AtanArgument = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (7418373789209958995781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7418373789209958995781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082F03AtanMagnitude = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7418373789209958995781 : Int) * 263100601825000000000 = (7418373789209958995781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082F03AtanArgument = q11EdgeS002G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082F03AtanMagnitude = q11EdgeS002G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G039082F03AtanMagnitude = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (7418373789209958995781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7155273187384958995780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (7418373789209958995781 : Int) = (263100601825000000000 : Int) * 1 * (7418373789209958995781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082F03AtanMagnitude) = N3.frac (263100601825000000000) (7418373789209958995781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082F03AtanReduced = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hInt14 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 7418373789209958995781 = (263100601825000000000 : Int) * 7418373789209958995781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082F03AtanMagnitude) = q11EdgeS002G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082F03AtanIndex_exact : atIdx q11EdgeS002G039082F03AtanReduced = q11EdgeS002G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G039082F03AtanReduced = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7418373789209958995781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7418373789209958995780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 7418373789209958995781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5313568974609958995780 rfl
  have hBridge13 : q11EdgeS002G039082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082F03AtanIndex]
theorem q11EdgeS002G039082F03AtanRatio_exact : (q11EdgeS002G039082F03AtanReduced - (q11EdgeS002G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082F03AtanReduced * ((q11EdgeS002G039082F03AtanIndex : Rat) / 4)) = q11EdgeS002G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G039082F03AtanReduced = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 7418373789209958995781) * (7418373789209958995781 : Int) = (263100601825000000000 : Int) * 7418373789209958995781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082F03AtanReduced - ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (7418373789209958995781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7418373789209958995781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082F03AtanReduced * ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082F03AtanReduced * ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (7418373789209958995781 : Int) = (263100601825000000000 : Int) * 7418373789209958995781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F03AtanReduced - ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F03AtanReduced * ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (7418373789209958995781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082F03AtanRatio = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hInt35 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7418373789209958995781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 7418373789209958995781 = (263100601825000000000 : Int) * 7418373789209958995781 := rfl
  have hBridge38 : ((q11EdgeS002G039082F03AtanReduced - ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F03AtanReduced * ((q11EdgeS002G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082F03AtanDown_exact : rdn q11EdgeS002G039082F03AtanRatio = q11EdgeS002G039082F03AtanDown := by
  have hBridge1 : q11EdgeS002G039082F03AtanRatio = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hInt2 : 0 < (7418373789209958995781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38995361948 : Int) * 7418373789209958995781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5652378284481300058612 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((38995361948 : Int)+1) * 7418373789209958995781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1765995504728658937168 rfl
  have hBridge5 : (rdn q11EdgeS002G039082F03AtanRatio) = N3.frac (38995361948) 1099511627776 := root129_rdn_cert (38995361948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38995361948 : Int) * 274877906944 = (9748840487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082F03AtanRatio) = q11EdgeS002G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082F03AtanUp_exact : rup q11EdgeS002G039082F03AtanRatio = q11EdgeS002G039082F03AtanUp := by
  have hBridge1 : q11EdgeS002G039082F03AtanRatio = N3.frac (263100601825000000000) (7418373789209958995781) := rfl
  have hInt2 : 0 < (7418373789209958995781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38995361949 : Int)-1) * 7418373789209958995781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5652378284481300058611 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (38995361949 : Int) * 7418373789209958995781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1765995504728658937169 rfl
  have hBridge5 : (rup q11EdgeS002G039082F03AtanRatio) = N3.frac (38995361949) 1099511627776 := root129_rup_cert (38995361949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F03AtanUp = N3.frac (38995361949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38995361949 : Int) * 1099511627776 = (38995361949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082F03AtanRatio) = q11EdgeS002G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082F03AtanH0 : Rat := ((8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G039082F03AtanH1 : Rat := ((37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G039082F03AtanH2 : Rat := ((298663573110183085207788585980556569013601801885925898585468236880663253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G039082F03AtanH3 : Rat := ((564637717507860768217136675308655105462508579679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G039082F03AtanH4 : Rat := ((830281141967488824035975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F03AtanP1 : Rat := ((95039890840970397169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G039082F03AtanP2 : Rat := ((9032580851063568787627351734585603214561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G039082F03AtanP3 : Rat := ((858455498097321066363570349243850726497639647268807293977809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G039082F03AtanP4 : Rat := ((81587516831000264628692246994079519379228941629735452155538565922452176602422721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G039082F03AtanP5 : Rat := ((7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G039082F03AtanP6 : Rat := ((736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G039082F03AtanH6_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 6 0 = q11EdgeS002G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082F03AtanH5_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 5 1 = q11EdgeS002G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-95039890840970397169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH6)) = q11EdgeS002G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 5 0 q11EdgeS002G039082F03AtanH6 q11EdgeS002G039082F03AtanH5 q11EdgeS002G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc708a62399dacd2 : q11EdgeS002G039082F03AtanH4 = N3.frac (830281141967488824035975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanH4_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 4 2 = q11EdgeS002G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH4 = N3.frac (830281141967488824035975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cc708a62399dacd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-95039890840970397169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-95039890840970397169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH5) = N3.frac (-95039890840970397169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-95039890840970397169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830281141967488824035975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH5)) = N3.frac (830281141967488824035975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830281141967488824035975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830281141967488824035975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH5)) = q11EdgeS002G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 4 1 q11EdgeS002G039082F03AtanH5 q11EdgeS002G039082F03AtanH4 q11EdgeS002G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f1360d5a4e0a4bf : q11EdgeS002G039082F03AtanH3 = N3.frac (564637717507860768217136675308655105462508579679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanH3_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 3 3 = q11EdgeS002G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH3 = N3.frac (564637717507860768217136675308655105462508579679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f1360d5a4e0a4bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH4 = N3.frac (830281141967488824035975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cc708a62399dacd2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-95039890840970397169 : Int) * (830281141967488824035975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-78909829099906383134938370477852649294154775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH4) = N3.frac (-78909829099906383134938370477852649294154775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-78909829099906383134938370477852649294154775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564637717507860768217136675308655105462508579679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH4)) = N3.frac (564637717507860768217136675308655105462508579679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564637717507860768217136675308655105462508579679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564637717507860768217136675308655105462508579679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH4)) = q11EdgeS002G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 3 2 q11EdgeS002G039082F03AtanH4 q11EdgeS002G039082F03AtanH3 q11EdgeS002G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_536114bb865e300a : q11EdgeS002G039082F03AtanH2 = N3.frac (298663573110183085207788585980556569013601801885925898585468236880663253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanH2_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 2 4 = q11EdgeS002G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH2 = N3.frac (298663573110183085207788585980556569013601801885925898585468236880663253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_536114bb865e300a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH3 = N3.frac (564637717507860768217136675308655105462508579679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f1360d5a4e0a4bf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95039890840970397169 : Int) * (564637717507860768217136675308655105462508579679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-53663107036641767095855460863419179137371094240793817001718712528751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH3) = N3.frac (-53663107036641767095855460863419179137371094240793817001718712528751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-53663107036641767095855460863419179137371094240793817001718712528751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298663573110183085207788585980556569013601801885925898585468236880663253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH3)) = N3.frac (298663573110183085207788585980556569013601801885925898585468236880663253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298663573110183085207788585980556569013601801885925898585468236880663253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298663573110183085207788585980556569013601801885925898585468236880663253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH3)) = q11EdgeS002G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 2 3 q11EdgeS002G039082F03AtanH3 q11EdgeS002G039082F03AtanH2 q11EdgeS002G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bedd641baa9cb7b1 : q11EdgeS002G039082F03AtanH1 = N3.frac (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanH1_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 1 5 = q11EdgeS002G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH1 = N3.frac (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bedd641baa9cb7b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH2 = N3.frac (298663573110183085207788585980556569013601801885925898585468236880663253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_536114bb865e300a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-95039890840970397169 : Int) * (298663573110183085207788585980556569013601801885925898585468236880663253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-28384953386565981996392192120347374502083686910080855844935212996356617153527719531553530757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH2) = N3.frac (-28384953386565981996392192120347374502083686910080855844935212996356617153527719531553530757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-28384953386565981996392192120347374502083686910080855844935212996356617153527719531553530757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH2)) = N3.frac (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH2)) = q11EdgeS002G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 1 4 q11EdgeS002G039082F03AtanH2 q11EdgeS002G039082F03AtanH1 q11EdgeS002G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_017cf24bea005237 : q11EdgeS002G039082F03AtanH0 = N3.frac (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanH0_exact : hsum (-q11EdgeS002G039082F03AtanDown ^ 2) 0 6 = q11EdgeS002G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge8 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (-95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F03AtanH0 = N3.frac (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_017cf24bea005237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F03AtanH1 = N3.frac (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bedd641baa9cb7b1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-95039890840970397169 : Int) * (37616039889274736892244484129684961041729052228036421055910940291072609802472934610737629977723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3575024324946259179626179892420825006450893523666009407845192987446846629315526563984723629908487464889471932266187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH1) = N3.frac (-3575024324946259179626179892420825006450893523666009407845192987446846629315526563984723629908487464889471932266187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3575024324946259179626179892420825006450893523666009407845192987446846629315526563984723629908487464889471932266187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH1)) = N3.frac (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F03AtanDown ^ 2)) * q11EdgeS002G039082F03AtanH1)) = q11EdgeS002G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F03AtanDown ^ 2) 0 5 q11EdgeS002G039082F03AtanH1 q11EdgeS002G039082F03AtanH0 q11EdgeS002G039082F03AtanH1_exact hBridge33
theorem q11EdgeS002G039082F03AtanP0_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4ce10778ee7e336 : q11EdgeS002G039082F03AtanP1 = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP1_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP1 = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4ce10778ee7e336
  have hBridge2 : q11EdgeS002G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP0 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95039890840970397169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (95039890840970397169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP0 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 0 q11EdgeS002G039082F03AtanP0 q11EdgeS002G039082F03AtanP1 q11EdgeS002G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1b2e2adaa9779a5 : q11EdgeS002G039082F03AtanP2 = N3.frac (9032580851063568787627351734585603214561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP2_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP2 = N3.frac (9032580851063568787627351734585603214561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1b2e2adaa9779a5
  have hBridge2 : q11EdgeS002G039082F03AtanP1 = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4ce10778ee7e336
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95039890840970397169 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (9032580851063568787627351734585603214561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP1 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (9032580851063568787627351734585603214561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9032580851063568787627351734585603214561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (9032580851063568787627351734585603214561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP1 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 1 q11EdgeS002G039082F03AtanP1 q11EdgeS002G039082F03AtanP2 q11EdgeS002G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f71484c44c9c249a : q11EdgeS002G039082F03AtanP3 = N3.frac (858455498097321066363570349243850726497639647268807293977809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP3_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP3 = N3.frac (858455498097321066363570349243850726497639647268807293977809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f71484c44c9c249a
  have hBridge2 : q11EdgeS002G039082F03AtanP2 = N3.frac (9032580851063568787627351734585603214561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1b2e2adaa9779a5
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9032580851063568787627351734585603214561 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (858455498097321066363570349243850726497639647268807293977809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP2 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (858455498097321066363570349243850726497639647268807293977809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858455498097321066363570349243850726497639647268807293977809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (858455498097321066363570349243850726497639647268807293977809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP2 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 2 q11EdgeS002G039082F03AtanP2 q11EdgeS002G039082F03AtanP3 q11EdgeS002G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af66cb7a121bb0ac : q11EdgeS002G039082F03AtanP4 = N3.frac (81587516831000264628692246994079519379228941629735452155538565922452176602422721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP4_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP4 = N3.frac (81587516831000264628692246994079519379228941629735452155538565922452176602422721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af66cb7a121bb0ac
  have hBridge2 : q11EdgeS002G039082F03AtanP3 = N3.frac (858455498097321066363570349243850726497639647268807293977809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f71484c44c9c249a
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858455498097321066363570349243850726497639647268807293977809 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (81587516831000264628692246994079519379228941629735452155538565922452176602422721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP3 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (81587516831000264628692246994079519379228941629735452155538565922452176602422721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81587516831000264628692246994079519379228941629735452155538565922452176602422721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (81587516831000264628692246994079519379228941629735452155538565922452176602422721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP3 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 3 q11EdgeS002G039082F03AtanP3 q11EdgeS002G039082F03AtanP4 q11EdgeS002G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e99387ab4d9767c7 : q11EdgeS002G039082F03AtanP5 = N3.frac (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP5_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP5 = N3.frac (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e99387ab4d9767c7
  have hBridge2 : q11EdgeS002G039082F03AtanP4 = N3.frac (81587516831000264628692246994079519379228941629735452155538565922452176602422721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af66cb7a121bb0ac
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81587516831000264628692246994079519379228941629735452155538565922452176602422721 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP4 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP4 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 4 q11EdgeS002G039082F03AtanP4 q11EdgeS002G039082F03AtanP5 q11EdgeS002G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66c63a392e969112 : q11EdgeS002G039082F03AtanP6 = N3.frac (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanP6_exact : (q11EdgeS002G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G039082F03AtanP6 = N3.frac (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_66c63a392e969112
  have hBridge2 : q11EdgeS002G039082F03AtanP5 = N3.frac (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e99387ab4d9767c7
  have hBridge3 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9748840487 : Int) * (9748840487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (95039890840970397169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F03AtanDown ^ 2) = (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanDown) := pow_two q11EdgeS002G039082F03AtanDown
  have hBridge10 : (q11EdgeS002G039082F03AtanDown ^ 2) = N3.frac (95039890840970397169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7754068693604100173680566794505569440736886701225273473300789535670668341456124949088654686999676849 : Int) * (95039890840970397169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F03AtanP5 * (q11EdgeS002G039082F03AtanDown ^ 2)) = N3.frac (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F03AtanP5 * (q11EdgeS002G039082F03AtanDown ^ 2)) = q11EdgeS002G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F03AtanDown ^ 2) 5 q11EdgeS002G039082F03AtanP5 q11EdgeS002G039082F03AtanP6 q11EdgeS002G039082F03AtanP5_exact hBridge19
def q11EdgeS002G039082F03AtanSeries : QI := ⟨((81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Rat) / (45045 * 2 ^ 494)), ((81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G039082F03AtanShifted : QI := ⟨((81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Rat) / (45045 * 2 ^ 494)), ((81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G039082F03AtanPositive : QI := ⟨((67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G039082F03AtanValue : QI := ⟨((1688129801909 : Rat) / 1099511627776), ((1688129801911 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5790012a5b879b6a : q11EdgeS002G039082F03AtanSeries.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_049d4c17c818d964 : q11EdgeS002G039082F03AtanSeries.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanSeries_exact : atser q11EdgeS002G039082F03AtanRatio = q11EdgeS002G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082F03AtanRatio q11EdgeS002G039082F03AtanDown q11EdgeS002G039082F03AtanUp q11EdgeS002G039082F03AtanH0 q11EdgeS002G039082F03AtanP6 q11EdgeS002G039082F03AtanSeries
    q11EdgeS002G039082F03AtanDown_exact q11EdgeS002G039082F03AtanUp_exact q11EdgeS002G039082F03AtanH0_exact q11EdgeS002G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03AtanDown = N3.frac (9748840487) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G039082F03AtanUp = N3.frac (38995361949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F03AtanH0 = N3.frac (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_017cf24bea005237
  have hBridge7 : q11EdgeS002G039082F03AtanP6 = N3.frac (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_66c63a392e969112
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9748840487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9748840487 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9748840487 : Int) * (8529421942581733145229553441794930539656130142236507284619707097369517274510549146470417312193606055997295902218553653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (83151973964546989392843721502300616796352440588376330945771032948917201205394334627714097440898745501234827454067428974948149011 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) = N3.frac (83151973964546989392843721502300616796352440588376330945771032948917201205394334627714097440898745501234827454067428974948149011) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9748840487 : Int) * (736945842213519612991531056394470061747377170585921673280397446165696488612713602885673247923209554482518230678184440481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) = N3.frac (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat)) = N3.frac (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((83151973964546989392843721502300616796352440588376330945771032948917201205394334627714097440898745501234827454067428974948149011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) - ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat))) = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((83151973964546989392843721502300616796352440588376330945771032948917201205394334627714097440898745501234827454067428974948149011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7184367463297473701900409150696289980872220526667538720686724726631544838741356834747491391606573971724406060951089941014614554247 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81676211725602223664500655789361615939297309698494428770927942225148458462785508843776655353720862513843311040623887885000297003537913038087314609834303 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) + ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat))) = N3.frac (81676211725602223664500655789361615939297309698494428770927942225148458462785508843776655353720862513843311040623887885000297003537913038087314609834303) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38995361949 : Int) * 274877906944 - (9748840487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G039082F03AtanUp - q11EdgeS002G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((81676211725602223664500655789361615939297309698494428770927942225148458462785508843776655353720862513843311040623887885000297003537913038087314609834303 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) + ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F03AtanUp - q11EdgeS002G039082F03AtanDown)) = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082F03AtanSeries.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5790012a5b879b6a
  have hBridge52 : q11EdgeS002G039082F03AtanSeries.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_049d4c17c818d964
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) - ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat))) = q11EdgeS002G039082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanH0) + ((q11EdgeS002G039082F03AtanDown * q11EdgeS002G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F03AtanUp - q11EdgeS002G039082F03AtanDown)) = q11EdgeS002G039082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b12f7bdce9b3eed5 : q11EdgeS002G039082F03AtanShifted.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02dc74d660f0eb6b : q11EdgeS002G039082F03AtanShifted.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanShifted_exact : atanS q11EdgeS002G039082F03AtanReduced = q11EdgeS002G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082F03AtanReduced q11EdgeS002G039082F03AtanRatio q11EdgeS002G039082F03AtanIndex q11EdgeS002G039082F03AtanSeries q11EdgeS002G039082F03AtanShifted
    q11EdgeS002G039082F03AtanIndex_exact q11EdgeS002G039082F03AtanRatio_exact q11EdgeS002G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03AtanSeries.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5790012a5b879b6a
  have hBridge5 : q11EdgeS002G039082F03AtanSeries.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_049d4c17c818d964
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082F03AtanSeries.lo) = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082F03AtanSeries.hi) = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082F03AtanShifted.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b12f7bdce9b3eed5
  have hBridge17 : q11EdgeS002G039082F03AtanShifted.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02dc74d660f0eb6b
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082F03AtanSeries.lo) = q11EdgeS002G039082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082F03AtanSeries.hi) = q11EdgeS002G039082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c5138e82c8c0ff5 : q11EdgeS002G039082F03AtanPositive.lo = N3.frac (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f45e47be409fd8b2 : q11EdgeS002G039082F03AtanPositive.hi = N3.frac (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F03AtanPositive_exact : atanP q11EdgeS002G039082F03AtanMagnitude = q11EdgeS002G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082F03AtanMagnitude q11EdgeS002G039082F03AtanReduced q11EdgeS002G039082F03AtanShifted q11EdgeS002G039082F03AtanPositive
    q11EdgeS002G039082F03AtanReduced_exact q11EdgeS002G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03AtanMagnitude = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (7418373789209958995781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7155273187384958995780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082F03AtanShifted.lo = N3.frac (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b12f7bdce9b3eed5
  have hBridge24 : q11EdgeS002G039082F03AtanShifted.hi = N3.frac (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02dc74d660f0eb6b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (81676211727697612485997974981988450558581480210491854376826197714772760928199390234693007958919472170125005748507698943288569642578941270430415229323583 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F03AtanShifted.hi) = N3.frac (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (81676211725602223614712989268710123185127474284169139203483453975342415128426506488220049621243259649043195696790330260950163001146859746856035748902593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F03AtanShifted.lo) = N3.frac (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082F03AtanPositive.lo = N3.frac (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c5138e82c8c0ff5
  have hBridge46 : q11EdgeS002G039082F03AtanPositive.hi = N3.frac (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f45e47be409fd8b2
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F03AtanShifted.hi) = q11EdgeS002G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F03AtanShifted.lo) = q11EdgeS002G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082F03AtanValue_exact : atanI q11EdgeS002G039082F03AtanArgument = q11EdgeS002G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082F03AtanArgument q11EdgeS002G039082F03AtanMagnitude q11EdgeS002G039082F03AtanPositive q11EdgeS002G039082F03AtanValue
    q11EdgeS002G039082F03AtanMagnitude_exact q11EdgeS002G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03AtanArgument = N3.frac (7418373789209958995781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (7418373789209958995781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7418373789209958995781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F03AtanPositive.lo = N3.frac (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c5138e82c8c0ff5
  have hBridge10 : q11EdgeS002G039082F03AtanPositive.hi = N3.frac (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f45e47be409fd8b2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688129801909 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3200744656128891412070752091881098987654686126778929515336895388010992530655411346469012676682258002561032177720401518276335331151561218839953222811384978296052645888 rfl
  have hInt13 : (67468420336852169662900512182654954115612838687255319028723522011333917034400181636531861712821730165475239721558701459089465051136096928347197516295146980713262914813 : Int) * 1099511627776 < ((1688129801909 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40742743921678567982486762663129268588109564915828453450428956251465529336574695640505733702222428197718469107393273896825369063996420284791872082788615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G039082F03AtanPositive.lo) = N3.frac (1688129801909) 1099511627776 := root129_rdn_cert (1688129801909 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688129801911 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3200745941833818884949659955933668193558718321155577091343073175210627703236623891102880135911344042444628521759261772904462913557087936952181419306226466087675887615 rfl
  have hInt17 : (67468420336892136034108789075946791541016069184124599900517724578715654087316720011597701321701570667013999295809284320830044202791616811533362385172227182115699385091 : Int) * 1099511627776 ≤ (1688129801911 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40742742635973640509607854799076699382205532721451805874422778464265894163993483095871866242993342157834872763354413642197241481590893566679643886293773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G039082F03AtanPositive.hi) = N3.frac (1688129801911) 1099511627776 := root129_rup_cert (1688129801911 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082F03AtanValue.lo = N3.frac (1688129801909) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082F03AtanValue.hi = N3.frac (1688129801911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688129801909 : Int) * 1099511627776 = (1688129801909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082F03AtanPositive.lo) = q11EdgeS002G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688129801911 : Int) * 1099511627776 = (1688129801911 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082F03AtanPositive.hi) = q11EdgeS002G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082F03 : EV := ⟨⟨((5354330377401 : Rat) / 1099511627776), ((5354330377405 : Rat) / 1099511627776)⟩, ⟨((974734842645 : Rat) / 549755813888), ((3898939370581 : Rat) / 2199023255552)⟩, ⟨((1688129801909 : Rat) / 1099511627776), ((1688129801911 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082F03AtU_exact : edge q11EdgeS002G039082F03U q11EdgeS002G039082Y = q11EdgeS002G039082F03 := by
  refine q11Edge082_exact q11EdgeS002G039082F03U q11EdgeS002G039082Y q11EdgeS002G039082F03LogArgument q11EdgeS002G039082F03AtanArgument q11EdgeS002G039082F03LogValue q11EdgeS002G039082F03AtanValue q11EdgeS002G039082F03
    q11EdgeS002G039082F03LogArgument_exact q11EdgeS002G039082F03AtanArgument_exact q11EdgeS002G039082F03LogValue_exact q11EdgeS002G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F03U = N3.frac (7418373789209958995781) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (7418373789209958995781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7418373789209958995781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082F03LogValue.lo = N3.frac (974734842645) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G039082F03LogValue.hi = N3.frac (3898939370581) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (974734842645 : Int) * (549755813888 : Int) = (974734842645 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) = N3.frac (974734842645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3898939370581 : Int) * (2199023255552 : Int) = (3898939370581 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) = N3.frac (3898939370581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082F03AtanValue.lo = N3.frac (1688129801909) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082F03AtanValue.hi = N3.frac (1688129801911) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((974734842645 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (424979028757 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (424979028757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7418373789209958995781 : Int) * (424979028757 : Int) * (693000172541629816777327247360000 : Int) = (3152653287894834220378804440674217 : Int) * 1260559970508674845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (3152653287894834220378804440674217) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1688129801909 : Int) * (4331251078385186354858295296 : Int) = (1387962396378049793387265625 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.lo) = N3.frac (1387962396378049793387265625) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (40764716031860577457489838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3152653287894834220378804440674217 : Int) * 4331251078385186354858295296 + (1387962396378049793387265625 : Int) * 693000172541629816777327247360000) * (40764716031860577457489838080000 : Int) = (198513368900901305136515702392601 : Int) * 693000172541629816777327247360000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.lo)) = N3.frac (198513368900901305136515702392601) (40764716031860577457489838080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3898939370581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699916115029 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (1699916115029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7418373789209958995781 : Int) * (1699916115029 : Int) * (2772000690166519267109308989440000 : Int) = (12610613151586755255304427721692649 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (12610613151586755255304427721692649) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1688129801911 : Int) * (4331251078385186354858295296 : Int) = (1387962396379694172148671875 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.hi) = N3.frac (1387962396379694172148671875) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12610613151586755255304427721692649 : Int) * 4331251078385186354858295296 + (1387962396379694172148671875 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (13498909085269759525479577721692649 : Int) * 2772000690166519267109308989440000 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.hi)) = N3.frac (13498909085269759525479577721692649) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (40764716031860577457489838080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5354330377401 : Int) * 40764716031860577457489838080000 ≤ (198513368900901305136515702392601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10929205997892073663922098405376 rfl
  have hInt80 : (198513368900901305136515702392601 : Int) * 1099511627776 < ((5354330377401 : Int)+1) * 40764716031860577457489838080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29835510033968503793567739674623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.lo))) = N3.frac (5354330377401) 1099511627776 := root129_rdn_cert (5354330377401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5354330377405 : Int)-1) * 2772000690166519267109308989440000 < (13498909085269759525479577721692649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1740900861707962273464957349658623 rfl
  have hInt84 : (13498909085269759525479577721692649 : Int) * 1099511627776 ≤ (5354330377405 : Int) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031099828458556993644351639781376 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.hi))) = N3.frac (5354330377405) 1099511627776 := root129_rup_cert (5354330377405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082F03.g.lo = N3.frac (5354330377401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5354330377401 : Int) * 1099511627776 = (5354330377401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.lo))) = q11EdgeS002G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082F03.g.hi = N3.frac (5354330377405) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5354330377405 : Int) * 1099511627776 = (5354330377405 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F03AtanValue.hi))) = q11EdgeS002G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082F03.l.lo = N3.frac (974734842645) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (974734842645 : Int) * 549755813888 = (974734842645 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.lo) = q11EdgeS002G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082F03.l.hi = N3.frac (3898939370581) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3898939370581 : Int) * 2199023255552 = (3898939370581 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F03LogValue.hi) = q11EdgeS002G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082F03.a.lo = N3.frac (1688129801909) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688129801909 : Int) * 1099511627776 = (1688129801909 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082F03AtanValue.lo = q11EdgeS002G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082F03.a.hi = N3.frac (1688129801911) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688129801911 : Int) * 1099511627776 = (1688129801911 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082F03AtanValue.hi = q11EdgeS002G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082F03_exact : edge (q11EdgeS002G039082X + frequencyEdge 3) q11EdgeS002G039082Y = q11EdgeS002G039082F03 := by
  rw [q11EdgeS002G039082F03U_exact]
  exact q11EdgeS002G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
