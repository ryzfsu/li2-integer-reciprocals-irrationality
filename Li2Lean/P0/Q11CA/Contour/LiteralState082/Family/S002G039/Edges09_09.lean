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
def q11EdgeS002G039082F00U : Rat := ((3636693877683934460781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082F00LogArgument : Rat := ((13294764286664488854381510022517797227129961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082F00AtanArgument : Rat := ((3636693877683934460781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082F00U_exact : q11EdgeS002G039082X + frequencyEdge 0 = q11EdgeS002G039082F00U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 2 + (1 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (3636693877683934460781 : Int) * 1260559970508674845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G039082X + frequencyEdge 0) = N3.frac (3636693877683934460781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082F00U = N3.frac (3636693877683934460781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3636693877683934460781 : Int) * 1260559970508674845000 = (3636693877683934460781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X + frequencyEdge 0) = q11EdgeS002G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082F00LogArgument_exact : q11EdgeS002G039082F00U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082F00LogArgument := by
  have hBridge1 : q11EdgeS002G039082F00U = N3.frac (3636693877683934460781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3636693877683934460781 : Int) * (3636693877683934460781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (13225542359983811661050885022517797227129961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082F00U * q11EdgeS002G039082F00U) = N3.frac (13225542359983811661050885022517797227129961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00U ^ 2) = (q11EdgeS002G039082F00U * q11EdgeS002G039082F00U) := pow_two q11EdgeS002G039082F00U
  have hBridge8 : (q11EdgeS002G039082F00U ^ 2) = N3.frac (13225542359983811661050885022517797227129961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13225542359983811661050885022517797227129961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082F00U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082F00LogArgument = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 = (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082F00U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082F00AtanArgument_exact : q11EdgeS002G039082F00U / q11EdgeS002G039082Y = q11EdgeS002G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G039082F00U = N3.frac (3636693877683934460781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3636693877683934460781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (3636693877683934460781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082F00U / q11EdgeS002G039082Y) = N3.frac (3636693877683934460781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082F00AtanArgument = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3636693877683934460781 : Int) * 263100601825000000000 = (3636693877683934460781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082F00U / q11EdgeS002G039082Y) = q11EdgeS002G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082F00LogK : Int := 3
def q11EdgeS002G039082F00LogDown : Rat := ((574954479585 : Rat) / 549755813888)
def q11EdgeS002G039082F00LogUp : Rat := ((1149908959171 : Rat) / 1099511627776)
def q11EdgeS002G039082F00LogY : Rat := ((25198665697 : Rat) / 1124710293473)
theorem q11EdgeS002G039082F00LogK_exact : logRed q11EdgeS002G039082F00LogArgument = q11EdgeS002G039082F00LogK := by
  have hBridge1 : q11EdgeS002G039082F00LogArgument = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (516774850309321600901031594524008289495641 : Int) * 13294764286664488854381510022517797227129961 + (-4323694376540536636392356373431740416517386 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082F00LogArgument.num = (13294764286664488854381510022517797227129961 : Int) ∧ q11EdgeS002G039082F00LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (516774850309321600901031594524008289495641) (-4323694376540536636392356373431740416517386) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13294764286664488854381510022517797227129961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13294764286664488854381510022517797227129961 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13294764286664488854381510022517797227129961 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12712091513990649559717275183486192200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13294764286664488854381510022517797227129961 : Int) * 1 * (12712091513990649559717275183486192200000000 : Int) = (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082F00LogArgument / pow2z (3 : Int)) = N3.frac (13294764286664488854381510022517797227129961) (12712091513990649559717275183486192200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12712091513990649559717275183486192200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12712091513990649559717275183486192199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13294764286664488854381510022517797227129961 : Int) * 3 ≤ (4 : Int) * 12712091513990649559717275183486192200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10964073195969131675724570666391377118610117 rfl
  have hBridge42 : (q11EdgeS002G039082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12712091513990649559717275183486192200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12712091513990649559717275183486192199999999 rfl
  have hInt45 : (2 : Int) * 12712091513990649559717275183486192200000000 ≤ (13294764286664488854381510022517797227129961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14460109832012167443709979700581007281389883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13294764286664488854381510022517797227129961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G039082F00LogDown_exact : rdn (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK) = q11EdgeS002G039082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogArgument = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12712091513990649559717275183486192200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13294764286664488854381510022517797227129961 : Int) * 1 * (12712091513990649559717275183486192200000000 : Int) = (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK) = N3.frac (13294764286664488854381510022517797227129961) (12712091513990649559717275183486192200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12712091513990649559717275183486192200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149908959170 : Int) * 12712091513990649559717275183486192200000000 ≤ (13294764286664488854381510022517797227129961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1926301529312848864323598362990133809396736 rfl
  have hInt18 : (13294764286664488854381510022517797227129961 : Int) * 1099511627776 < ((1149908959170 : Int)+1) * 12712091513990649559717275183486192200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10785789984677800695393676820496058390603263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK)) = N3.frac (1149908959170) 1099511627776 := root129_rdn_cert (1149908959170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F00LogDown = N3.frac (574954479585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149908959170 : Int) * 549755813888 = (574954479585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK)) = q11EdgeS002G039082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F00LogUp_exact : rup (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK) = q11EdgeS002G039082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogArgument = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12712091513990649559717275183486192200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13294764286664488854381510022517797227129961 : Int) * 1 * (12712091513990649559717275183486192200000000 : Int) = (13294764286664488854381510022517797227129961 : Int) * 1589011439248831194964659397935774025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK) = N3.frac (13294764286664488854381510022517797227129961) (12712091513990649559717275183486192200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12712091513990649559717275183486192200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149908959171 : Int)-1) * 12712091513990649559717275183486192200000000 < (13294764286664488854381510022517797227129961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926301529312848864323598362990133809396735 rfl
  have hInt18 : (13294764286664488854381510022517797227129961 : Int) * 1099511627776 ≤ (1149908959171 : Int) * 12712091513990649559717275183486192200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10785789984677800695393676820496058390603264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK)) = N3.frac (1149908959171) 1099511627776 := root129_rup_cert (1149908959171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F00LogUp = N3.frac (1149908959171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149908959171 : Int) * 1099511627776 = (1149908959171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082F00LogArgument / pow2z q11EdgeS002G039082F00LogK)) = q11EdgeS002G039082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F00LogY_exact : logCoordinate q11EdgeS002G039082F00LogDown = q11EdgeS002G039082F00LogY := by
  have hBridge1 : q11EdgeS002G039082F00LogDown = N3.frac (574954479585) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((574954479585 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (25198665697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082F00LogDown - (1 : Rat)) = N3.frac (25198665697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((574954479585 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1124710293473 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082F00LogDown + (1 : Rat)) = N3.frac (1124710293473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25198665697 : Int) * 549755813888 * (1124710293473 : Int) = (25198665697 : Int) * 549755813888 * (1124710293473 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082F00LogDown - (1 : Rat)) / (q11EdgeS002G039082F00LogDown + (1 : Rat))) = N3.frac (25198665697) (1124710293473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082F00LogDown = ((q11EdgeS002G039082F00LogDown - (1 : Rat)) / (q11EdgeS002G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082F00LogDown = N3.frac (25198665697) (1124710293473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt23 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25198665697 : Int) * 1124710293473 = (25198665697 : Int) * 1124710293473 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082F00LogDown = q11EdgeS002G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082F00LogH0 : Rat := ((11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172 : Rat) / 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785)
def q11EdgeS002G039082F00LogH1 : Rat := ((2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443 : Rat) / 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665)
def q11EdgeS002G039082F00LogH2 : Rat := ((1403243378450171957242458940196767102493351835037326033581148552474971144032 : Rat) / 7013701170728262711337937552848622205793851743483062236579926065407644189385)
def q11EdgeS002G039082F00LogH3 : Rat := ((158477447170521935436374309696593354358603330056559 : Rat) / 1108909014896874524402178569880690314881480313282613)
def q11EdgeS002G039082F00LogH4 : Rat := ((13920420441461522130881300 : Rat) / 125232351180168056853771171)
def q11EdgeS002G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F00LogP1 : Rat := ((634972752909164495809 : Rat) / 1264973244244121786401729)
def q11EdgeS002G039082F00LogP2 : Rat := ((403190396937042868675646473175633178564481 : Rat) / 1600157308653498592210935887273723398097374189441)
def q11EdgeS002G039082F00LogP3 : Rat := ((256014916289652875011246994066339104077449491915620434760760129 : Rat) / 2024156182028358646850775628527740896333001946171157932634899297375943489)
def q11EdgeS002G039082F00LogP4 : Rat := ((162562496182250187458669131887258680045962531279658402651604594863688868219874799361 : Rat) / 2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481)
def q11EdgeS002G039082F00LogP5 : Rat := ((103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049 : Rat) / 3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649)
def q11EdgeS002G039082F00LogP6 : Rat := ((65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641 : Rat) / 4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121)
theorem q11EdgeS002G039082F00LogH6_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 6 0 = q11EdgeS002G039082F00LogH6 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082F00LogH5_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 5 1 = q11EdgeS002G039082F00LogH5 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1264973244244121786401729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH6)) = q11EdgeS002G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 5 0 q11EdgeS002G039082F00LogH6 q11EdgeS002G039082F00LogH5 q11EdgeS002G039082F00LogH6_exact hBridge32
theorem q11EdgeS002G039082F00LogH4_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 4 2 = q11EdgeS002G039082F00LogH4 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH4 = N3.frac (13920420441461522130881300) (125232351180168056853771171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13914705686685339650419019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (1 : Int) * (13914705686685339650419019 : Int) = (634972752909164495809 : Int) * 1264973244244121786401729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH5) = N3.frac (634972752909164495809) (13914705686685339650419019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13914705686685339650419019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125232351180168056853771171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13914705686685339650419019 + (634972752909164495809 : Int) * 9) * (125232351180168056853771171 : Int) = (13920420441461522130881300 : Int) * 9 * 13914705686685339650419019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH5)) = N3.frac (13920420441461522130881300) (125232351180168056853771171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125232351180168056853771171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125232351180168056853771171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13920420441461522130881300 : Int) * 125232351180168056853771171 = (13920420441461522130881300 : Int) * 125232351180168056853771171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH5)) = q11EdgeS002G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 4 1 q11EdgeS002G039082F00LogH5 q11EdgeS002G039082F00LogH4 q11EdgeS002G039082F00LogH5_exact hBridge32
theorem q11EdgeS002G039082F00LogH3_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 3 3 = q11EdgeS002G039082F00LogH3 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH3 = N3.frac (158477447170521935436374309696593354358603330056559) (1108909014896874524402178569880690314881480313282613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH4 = N3.frac (13920420441461522130881300) (125232351180168056853771171) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125232351180168056853771171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158415573556696360628882652840098616411640044754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (13920420441461522130881300 : Int) * (158415573556696360628882652840098616411640044754659 : Int) = (8839087689367829641665265213533992423326471700 : Int) * 1264973244244121786401729 * 125232351180168056853771171 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH4) = N3.frac (8839087689367829641665265213533992423326471700) (158415573556696360628882652840098616411640044754659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158415573556696360628882652840098616411640044754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1108909014896874524402178569880690314881480313282613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158415573556696360628882652840098616411640044754659 + (8839087689367829641665265213533992423326471700 : Int) * 7) * (1108909014896874524402178569880690314881480313282613 : Int) = (158477447170521935436374309696593354358603330056559 : Int) * 7 * 158415573556696360628882652840098616411640044754659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH4)) = N3.frac (158477447170521935436374309696593354358603330056559) (1108909014896874524402178569880690314881480313282613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1108909014896874524402178569880690314881480313282613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1108909014896874524402178569880690314881480313282613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158477447170521935436374309696593354358603330056559 : Int) * 1108909014896874524402178569880690314881480313282613 = (158477447170521935436374309696593354358603330056559 : Int) * 1108909014896874524402178569880690314881480313282613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH4)) = q11EdgeS002G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 3 2 q11EdgeS002G039082F00LogH4 q11EdgeS002G039082F00LogH3 q11EdgeS002G039082F00LogH4_exact hBridge32
theorem q11EdgeS002G039082F00LogH2_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 2 4 = q11EdgeS002G039082F00LogH2 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH2 = N3.frac (1403243378450171957242458940196767102493351835037326033581148552474971144032) (7013701170728262711337937552848622205793851743483062236579926065407644189385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH3 = N3.frac (158477447170521935436374309696593354358603330056559) (1108909014896874524402178569880690314881480313282613) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1108909014896874524402178569880690314881480313282613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1402740234145652542267587510569724441158770348696612447315985213081528837877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (158477447170521935436374309696593354358603330056559 : Int) * (1402740234145652542267587510569724441158770348696612447315985213081528837877 : Int) = (100628860903882994974285925408532266916297268142717253032667878688461231 : Int) * 1264973244244121786401729 * 1108909014896874524402178569880690314881480313282613 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH3) = N3.frac (100628860903882994974285925408532266916297268142717253032667878688461231) (1402740234145652542267587510569724441158770348696612447315985213081528837877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1402740234145652542267587510569724441158770348696612447315985213081528837877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7013701170728262711337937552848622205793851743483062236579926065407644189385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1402740234145652542267587510569724441158770348696612447315985213081528837877 + (100628860903882994974285925408532266916297268142717253032667878688461231 : Int) * 5) * (7013701170728262711337937552848622205793851743483062236579926065407644189385 : Int) = (1403243378450171957242458940196767102493351835037326033581148552474971144032 : Int) * 5 * 1402740234145652542267587510569724441158770348696612447315985213081528837877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH3)) = N3.frac (1403243378450171957242458940196767102493351835037326033581148552474971144032) (7013701170728262711337937552848622205793851743483062236579926065407644189385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7013701170728262711337937552848622205793851743483062236579926065407644189385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7013701170728262711337937552848622205793851743483062236579926065407644189385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1403243378450171957242458940196767102493351835037326033581148552474971144032 : Int) * 7013701170728262711337937552848622205793851743483062236579926065407644189385 = (1403243378450171957242458940196767102493351835037326033581148552474971144032 : Int) * 7013701170728262711337937552848622205793851743483062236579926065407644189385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH3)) = q11EdgeS002G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 2 3 q11EdgeS002G039082F00LogH3 q11EdgeS002G039082F00LogH2 q11EdgeS002G039082F00LogH3_exact hBridge32
theorem q11EdgeS002G039082F00LogH1_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 1 5 = q11EdgeS002G039082F00LogH1 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH1 = N3.frac (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443) (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH2 = N3.frac (1403243378450171957242458940196767102493351835037326033581148552474971144032) (7013701170728262711337937552848622205793851743483062236579926065407644189385) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7013701170728262711337937552848622205793851743483062236579926065407644189385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (1403243378450171957242458940196767102493351835037326033581148552474971144032 : Int) * (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) = (891021311016062241229438847839435516904647922388066982140421775702203564844624735319677199361888 : Int) * 1264973244244121786401729 * 7013701170728262711337937552848622205793851743483062236579926065407644189385 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH2) = N3.frac (891021311016062241229438847839435516904647922388066982140421775702203564844624735319677199361888) (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 + (891021311016062241229438847839435516904647922388066982140421775702203564844624735319677199361888 : Int) * 3) * (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) = (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443 : Int) * 3 * 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH2)) = N3.frac (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443) (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443 : Int) * 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 = (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443 : Int) * 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH2)) = q11EdgeS002G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 1 4 q11EdgeS002G039082F00LogH2 q11EdgeS002G039082F00LogH1 q11EdgeS002G039082F00LogH2_exact hBridge32
theorem q11EdgeS002G039082F00LogH0_exact : hsum (q11EdgeS002G039082F00LogY ^ 2) 0 6 = q11EdgeS002G039082F00LogH0 := by
  have hBridge1 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt2 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge6 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge8 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F00LogH0 = N3.frac (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172) (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F00LogH1 = N3.frac (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443) (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665) := rfl
  have hInt19 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (634972752909164495809 : Int) * (2958272462675991256751718778141458464955050511553989360985494362188907885137637241680431655255177443 : Int) * (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) = (1878422409480747744622043815160527996809340594991218015308791053702502660862435889131017240087226408981589841201924836387 : Int) * 1264973244244121786401729 * 8872144324094925583531468017880857088314437590894803882010061821239617044718377850835335934167446665 := rfl
  have hBridge23 : ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH1) = N3.frac (1878422409480747744622043815160527996809340594991218015308791053702502660862435889131017240087226408981589841201924836387) (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 + (1878422409480747744622043815160527996809340594991218015308791053702502660862435889131017240087226408981589841201924836387 : Int) * 1) * (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) = (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172 : Int) * 1 * 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH1)) = N3.frac (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172) (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172 : Int) * 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 = (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172 : Int) * 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F00LogY ^ 2) * q11EdgeS002G039082F00LogH1)) = q11EdgeS002G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 0 5 q11EdgeS002G039082F00LogH1 q11EdgeS002G039082F00LogH0 q11EdgeS002G039082F00LogH1_exact hBridge32
theorem q11EdgeS002G039082F00LogP0_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F00LogP0 := by
  have hBridge1 : q11EdgeS002G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082F00LogP1_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F00LogP1 := by
  have hBridge1 : q11EdgeS002G039082F00LogP1 = N3.frac (634972752909164495809) (1264973244244121786401729) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (634972752909164495809 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP0 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (634972752909164495809 : Int) * 1264973244244121786401729 = (634972752909164495809 : Int) * 1264973244244121786401729 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP0 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 0 q11EdgeS002G039082F00LogP0 q11EdgeS002G039082F00LogP1 q11EdgeS002G039082F00LogP0_exact hBridge19
theorem q11EdgeS002G039082F00LogP2_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F00LogP2 := by
  have hBridge1 : q11EdgeS002G039082F00LogP2 = N3.frac (403190396937042868675646473175633178564481) (1600157308653498592210935887273723398097374189441) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP1 = N3.frac (634972752909164495809) (1264973244244121786401729) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1600157308653498592210935887273723398097374189441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (634972752909164495809 : Int) * (634972752909164495809 : Int) * (1600157308653498592210935887273723398097374189441 : Int) = (403190396937042868675646473175633178564481 : Int) * 1264973244244121786401729 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP1 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (403190396937042868675646473175633178564481) (1600157308653498592210935887273723398097374189441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1600157308653498592210935887273723398097374189441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1600157308653498592210935887273723398097374189441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (403190396937042868675646473175633178564481 : Int) * 1600157308653498592210935887273723398097374189441 = (403190396937042868675646473175633178564481 : Int) * 1600157308653498592210935887273723398097374189441 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP1 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 1 q11EdgeS002G039082F00LogP1 q11EdgeS002G039082F00LogP2 q11EdgeS002G039082F00LogP1_exact hBridge19
theorem q11EdgeS002G039082F00LogP3_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F00LogP3 := by
  have hBridge1 : q11EdgeS002G039082F00LogP3 = N3.frac (256014916289652875011246994066339104077449491915620434760760129) (2024156182028358646850775628527740896333001946171157932634899297375943489) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP2 = N3.frac (403190396937042868675646473175633178564481) (1600157308653498592210935887273723398097374189441) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (1600157308653498592210935887273723398097374189441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024156182028358646850775628527740896333001946171157932634899297375943489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403190396937042868675646473175633178564481 : Int) * (634972752909164495809 : Int) * (2024156182028358646850775628527740896333001946171157932634899297375943489 : Int) = (256014916289652875011246994066339104077449491915620434760760129 : Int) * 1600157308653498592210935887273723398097374189441 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP2 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (256014916289652875011246994066339104077449491915620434760760129) (2024156182028358646850775628527740896333001946171157932634899297375943489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024156182028358646850775628527740896333001946171157932634899297375943489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024156182028358646850775628527740896333001946171157932634899297375943489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256014916289652875011246994066339104077449491915620434760760129 : Int) * 2024156182028358646850775628527740896333001946171157932634899297375943489 = (256014916289652875011246994066339104077449491915620434760760129 : Int) * 2024156182028358646850775628527740896333001946171157932634899297375943489 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP2 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 2 q11EdgeS002G039082F00LogP2 q11EdgeS002G039082F00LogP3 q11EdgeS002G039082F00LogP2_exact hBridge19
theorem q11EdgeS002G039082F00LogP4_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F00LogP4 := by
  have hBridge1 : q11EdgeS002G039082F00LogP4 = N3.frac (162562496182250187458669131887258680045962531279658402651604594863688868219874799361) (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP3 = N3.frac (256014916289652875011246994066339104077449491915620434760760129) (2024156182028358646850775628527740896333001946171157932634899297375943489) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (2024156182028358646850775628527740896333001946171157932634899297375943489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (256014916289652875011246994066339104077449491915620434760760129 : Int) * (634972752909164495809 : Int) * (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 : Int) = (162562496182250187458669131887258680045962531279658402651604594863688868219874799361 : Int) * 2024156182028358646850775628527740896333001946171157932634899297375943489 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP3 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (162562496182250187458669131887258680045962531279658402651604594863688868219874799361) (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162562496182250187458669131887258680045962531279658402651604594863688868219874799361 : Int) * 2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 = (162562496182250187458669131887258680045962531279658402651604594863688868219874799361 : Int) * 2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP3 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 3 q11EdgeS002G039082F00LogP3 q11EdgeS002G039082F00LogP4 q11EdgeS002G039082F00LogP3_exact hBridge19
theorem q11EdgeS002G039082F00LogP5_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F00LogP5 := by
  have hBridge1 : q11EdgeS002G039082F00LogP5 = N3.frac (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049) (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP4 = N3.frac (162562496182250187458669131887258680045962531279658402651604594863688868219874799361) (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162562496182250187458669131887258680045962531279658402651604594863688868219874799361 : Int) * (634972752909164495809 : Int) * (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 : Int) = (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049 : Int) * 2560503412437207960615142285102700458388005076737317137665241506851260330366054213805291755892481 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP4 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049) (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049 : Int) * 3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 = (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049 : Int) * 3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP4 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 4 q11EdgeS002G039082F00LogP4 q11EdgeS002G039082F00LogP5 q11EdgeS002G039082F00LogP4_exact hBridge19
theorem q11EdgeS002G039082F00LogP6_exact : (q11EdgeS002G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F00LogP6 := by
  have hBridge1 : q11EdgeS002G039082F00LogP6 = N3.frac (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641) (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121) := rfl
  have hBridge2 : q11EdgeS002G039082F00LogP5 = N3.frac (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049) (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649) := rfl
  have hBridge3 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hInt4 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge8 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge10 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge9.trans hBridge8
  have hInt11 : (3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103222755720628944962135003987860254123103577450677151248589490040937985699412643402670326786148600378049 : Int) * (634972752909164495809 : Int) * (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 : Int) = (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641 : Int) * 3238968308528839567373855067481709182100714716985594228247130938932939308762640019822910646522366078735698537493996499649 * 1264973244244121786401729 := rfl
  have hBridge15 : (q11EdgeS002G039082F00LogP5 * (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641) (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641 : Int) * 4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 = (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641 : Int) * 4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 := rfl
  have hBridge19 : (q11EdgeS002G039082F00LogP5 * (q11EdgeS002G039082F00LogY ^ 2)) = q11EdgeS002G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00LogY ^ 2) 5 q11EdgeS002G039082F00LogP5 q11EdgeS002G039082F00LogP6 q11EdgeS002G039082F00LogP5_exact hBridge19
def q11EdgeS002G039082F00LogPositive : QI := ⟨((1167823300329 : Rat) / 549755813888), ((583911650165 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082F00LogPositive_exact : logPos q11EdgeS002G039082F00LogArgument q11EdgeS002G039082F00LogK = q11EdgeS002G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082F00LogArgument q11EdgeS002G039082F00LogK q11EdgeS002G039082F00LogDown q11EdgeS002G039082F00LogUp q11EdgeS002G039082F00LogY q11EdgeS002G039082F00LogH0 q11EdgeS002G039082F00LogP6 q11EdgeS002G039082F00LogPositive
    q11EdgeS002G039082F00LogDown_exact q11EdgeS002G039082F00LogUp_exact q11EdgeS002G039082F00LogY_exact q11EdgeS002G039082F00LogH0_exact q11EdgeS002G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00LogDown = N3.frac (574954479585) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082F00LogUp = N3.frac (1149908959171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F00LogY = N3.frac (25198665697) (1124710293473) := rfl
  have hBridge7 : q11EdgeS002G039082F00LogH0 = N3.frac (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172) (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785) := rfl
  have hBridge8 : q11EdgeS002G039082F00LogP6 = N3.frac (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641) (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (574954479585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574954479584 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1124710293473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124710293472 rfl
  have hInt15 : (0 : Int) * 1124710293473 ≤ (25198665697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25198665697 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25198665697 : Int) * (11224903611461909848695029852639282843975785834950075218891617494456337207523410104575516407440085689228177022257899796120172 : Int) * (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) = (282852593586276643726417908962092461515173237617774964125853968118401992055484924526630248042221162839894666736613745079756671866139884 : Int) * 1124710293473 * 11223025189052429100950407808824122315978976494355084000876308703402634704862547668686385390199998462819195432416697871283785 := rfl
  have hBridge21 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0) = N3.frac (282852593586276643726417908962092461515173237617774964125853968118401992055484924526630248042221162839894666736613745079756671866139884) (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (282852593586276643726417908962092461515173237617774964125853968118401992055484924526630248042221162839894666736613745079756671866139884 : Int) * (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) = (565705187172553287452835817924184923030346475235549928251707936236803984110969849053260496084442325679789333473227490159513343732279768 : Int) * 1 * 12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) = N3.frac (565705187172553287452835817924184923030346475235549928251707936236803984110969849053260496084442325679789333473227490159513343732279768) (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4608172292426790387713108271215132523874469724610689690854998211686160485206304701699176440215208304437848949861286813448762022944463331380283905309260699233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25198665697 : Int) * (65543637362797969014224584484573681648779597651483692403066178390131283976378501502830769714768770079772073548507945876096641 : Int) * (4608172292426790387713108271215132523874469724610689690854998211686160485206304701699176440215208304437848949861286813448762022944463331380283905309260699233 : Int) = (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 1124710293473 * 4097208249243621784673108852809931594086844620535194288776595479325653173768252115130943493337685700444748764783395334060676218896987972921493121 := rfl
  have hBridge31 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) = N3.frac (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777) (4608172292426790387713108271215132523874469724610689690854998211686160485206304701699176440215208304437848949861286813448762022944463331380283905309260699233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1124710293473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25198665697 : Int) * (25198665697 : Int) * (1264973244244121786401729 : Int) = (634972752909164495809 : Int) * 1124710293473 * 1124710293473 := rfl
  have hBridge36 : (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) = N3.frac (634972752909164495809) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082F00LogY ^ 2) = (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogY) := pow_two q11EdgeS002G039082F00LogY
  have hBridge38 : (q11EdgeS002G039082F00LogY ^ 2) = N3.frac (634972752909164495809) (1264973244244121786401729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1264973244244121786401729 - (634972752909164495809 : Int) * 1) * (1264973244244121786401729 : Int) = (1264338271491212621905920 : Int) * 1 * 1264973244244121786401729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2)) = N3.frac (1264338271491212621905920) (1264973244244121786401729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4608172292426790387713108271215132523874469724610689690854998211686160485206304701699176440215208304437848949861286813448762022944463331380283905309260699233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1264973244244121786401729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4605859149552254390081268725603118109868576236551755607717099926208508410544073095278208458736917084801588780034961758282652071664671526610606728629022883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1264338271491212621905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 1264973244244121786401729 * (4605859149552254390081268725603118109868576236551755607717099926208508410544073095278208458736917084801588780034961758282652071664671526610606728629022883840 : Int) = (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 4608172292426790387713108271215132523874469724610689690854998211686160485206304701699176440215208304437848949861286813448762022944463331380283905309260699233 * (1264338271491212621905920 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))) = N3.frac (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777) (4605859149552254390081268725603118109868576236551755607717099926208508410544073095278208458736917084801588780034961758282652071664671526610606728629022883840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4605859149552254390081268725603118109868576236551755607717099926208508410544073095278208458736917084801588780034961758282652071664671526610606728629022883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * (2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 : Int) = (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 1 * 4605859149552254390081268725603118109868576236551755607717099926208508410544073095278208458736917084801588780034961758282652071664671526610606728629022883840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2)))) = N3.frac (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777) (2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G039082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G039082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G039082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1149908959171 : Int) * 549755813888 - (574954479585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149908959170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (574954479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1149908959170 : Int) = (1 : Int) * 1099511627776 * (574954479585 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) / q11EdgeS002G039082F00LogDown) = N3.frac (1) (1149908959170) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((565705187172553287452835817924184923030346475235549928251707936236803984110969849053260496084442325679789333473227490159513343732279768 : Int) * 2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 - (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305) * (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) = (1589428263385242067375217516101171710874597230301701605991447905536804968953829437676704700026728331292148152736037267009779937152368291097432478338935783671 : Int) * 12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 * 2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) = N3.frac (1589428263385242067375217516101171710874597230301701605991447905536804968953829437676704700026728331292148152736037267009779937152368291097432478338935783671) (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1589428263385242067375217516101171710874597230301701605991447905536804968953829437676704700026728331292148152736037267009779937152368291097432478338935783671 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568) * (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Int) = (35923510844142269889691679119166262017214030551469253395792181601867026424777631259845653273447807229496007716535997645929145134027383261534592297299159575204255610688949859 : Int) * 35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogK : Rat) * L2.lo)) = N3.frac (35923510844142269889691679119166262017214030551469253395792181601867026424777631259845653273447807229496007716535997645929145134027383261534592297299159575204255610688949859) (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((565705187172553287452835817924184923030346475235549928251707936236803984110969849053260496084442325679789333473227490159513343732279768 : Int) * 2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 + (1651612206470544725740009942105505257432100849253903880912043207020283868862134704107644665207650280896032503305348241279929039823623777 : Int) * 12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305) * (177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840 : Int) = (7947141316926210337130435860302322442136947682592755839601783058469126042429601842264647215938410400893318042122164478306888691270865084644271463827516980013 : Int) * 12622651954034028840913458709881609489046363090264275254495160150976921392587370728574716484611419889281526173731125400437160206616235305 * 2302929574776127195040634362801559054934288118275877803858549963104254205272036547639104229368458542400794390017480879141326035832335763305303364314511441920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) = N3.frac (7947141316926210337130435860302322442136947682592755839601783058469126042429601842264647215938410400893318042122164478306888691270865084644271463827516980013) (177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149908959170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7947141316926210337130435860302322442136947682592755839601783058469126042429601842264647215938410400893318042122164478306888691270865084644271463827516980013 : Int) * 1149908959170 + (1 : Int) * 177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840) * (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) = (1589428263416083739863486865795060238500385299597547021972154831478471631149730245690647080365626883730736503396216345746721424166153109908355424688058040073 : Int) * 177325577257761794018128845935720047229940185107242590897108347159027573805946814168211025661371307764861168031346027693882104759089853774508359052217381027840 * 1149908959170 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) / q11EdgeS002G039082F00LogDown)) = N3.frac (1589428263416083739863486865795060238500385299597547021972154831478471631149730245690647080365626883730736503396216345746721424166153109908355424688058040073) (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1589428263416083739863486865795060238500385299597547021972154831478471631149730245690647080365626883730736503396216345746721424166153109908355424688058040073 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568) * (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Int) = (35923510844156976345205950233538775599461128223386824198632734426367116173510277160719485463304558977075351019289923857951858884786790512619517094931651721060495413731996061 : Int) * 35465115451552358803625769187144009445988037021448518179421669431805514761189362833642205132274261552972233606269205538776420951817970754901671810443476205568 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) / q11EdgeS002G039082F00LogDown)) + ((q11EdgeS002G039082F00LogK : Rat) * L2.hi)) = N3.frac (35923510844156976345205950233538775599461128223386824198632734426367116173510277160719485463304558977075351019289923857951858884786790512619517094931651721060495413731996061) (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335646600658 : Int) * 16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 ≤ (35923510844142269889691679119166262017214030551469253395792181601867026424777631259845653273447807229496007716535997645929145134027383261534592297299159575204255610688949859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7629918931164549949739768750728108436233481698789115610034364245722248014803879974960300345919208739098745158098556073862669450422101337930468459678302190988204285135683584 rfl
  have hInt114 : (35923510844142269889691679119166262017214030551469253395792181601867026424777631259845653273447807229496007716535997645929145134027383261534592297299159575204255610688949859 : Int) * 1099511627776 < ((2335646600658 : Int)+1) * 16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9281165936099415086473996006020095530855235295233500861934128944950395055984199684331064863791037133862410545574427829438770288718395276001984605451681809011795714864316415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogK : Rat) * L2.lo))) = N3.frac (2335646600658) 1099511627776 := root129_rdn_cert (2335646600658 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335646600660 : Int)-1) * 16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 < (35923510844156976345205950233538775599461128223386824198632734426367116173510277160719485463304558977075351019289923857951858884786790512619517094931651721060495413731996061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6888752905212149075425881643155121570893041431713899787874004142171932445216972188132725381105385390230982410513269752935452496564810983446845712477757321449572043730190335 rfl
  have hInt118 : (35923510844156976345205950233538775599461128223386824198632734426367116173510277160719485463304558977075351019289923857951858884786790512619517094931651721060495413731996061 : Int) * 1099511627776 ≤ (2335646600660 : Int) * 16911084867263965036213764756748203967088716994022616471968493190672643070788079659291365209710245872961155703672983903301439739140496613932453065129984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10022331962051815960787883113593082396195675562308716684094489048500710625571107471158639828604860482730173293159714150365987242575685630485607352652226678550427956269809664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) / q11EdgeS002G039082F00LogDown)) + ((q11EdgeS002G039082F00LogK : Rat) * L2.hi))) = N3.frac (2335646600660) 1099511627776 := root129_rup_cert (2335646600660 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082F00LogPositive.lo = N3.frac (1167823300329) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G039082F00LogPositive.hi = N3.frac (583911650165) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335646600658 : Int) * 549755813888 = (1167823300329 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogK : Rat) * L2.lo))) = q11EdgeS002G039082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335646600660 : Int) * 274877906944 = (583911650165 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082F00LogY * q11EdgeS002G039082F00LogP6) / ((1 : Rat) - (q11EdgeS002G039082F00LogY ^ 2))))) + ((q11EdgeS002G039082F00LogUp - q11EdgeS002G039082F00LogDown) / q11EdgeS002G039082F00LogDown)) + ((q11EdgeS002G039082F00LogK : Rat) * L2.hi))) = q11EdgeS002G039082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082F00LogValue : QI := ⟨((1167823300329 : Rat) / 549755813888), ((583911650165 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082F00LogValue_exact : logI q11EdgeS002G039082F00LogArgument = q11EdgeS002G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082F00LogArgument q11EdgeS002G039082F00LogK q11EdgeS002G039082F00LogPositive q11EdgeS002G039082F00LogValue q11EdgeS002G039082F00LogK_exact q11EdgeS002G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00LogArgument = N3.frac (13294764286664488854381510022517797227129961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (13294764286664488854381510022517797227129961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13294764286664488854381510022517797227129960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F00LogPositive.lo = N3.frac (1167823300329) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G039082F00LogPositive.hi = N3.frac (583911650165) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G039082F00LogValue.lo = N3.frac (1167823300329) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G039082F00LogValue.hi = N3.frac (583911650165) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1167823300329 : Int) * 549755813888 = (1167823300329 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G039082F00LogPositive.lo = q11EdgeS002G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (583911650165 : Int) * 274877906944 = (583911650165 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G039082F00LogPositive.hi = q11EdgeS002G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082F00AtanMagnitude : Rat := ((3636693877683934460781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082F00AtanReduced : Rat := ((263100601825000000000 : Rat) / 3636693877683934460781)
def q11EdgeS002G039082F00AtanRatio : Rat := ((263100601825000000000 : Rat) / 3636693877683934460781)
def q11EdgeS002G039082F00AtanDown : Rat := ((39772686499 : Rat) / 549755813888)
def q11EdgeS002G039082F00AtanUp : Rat := ((79545372999 : Rat) / 1099511627776)
def q11EdgeS002G039082F00AtanIndex : Nat := 0
theorem q11EdgeS002G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082F00AtanArgument = q11EdgeS002G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082F00AtanArgument = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (3636693877683934460781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636693877683934460781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082F00AtanMagnitude = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3636693877683934460781 : Int) * 263100601825000000000 = (3636693877683934460781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082F00AtanArgument = q11EdgeS002G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082F00AtanMagnitude = q11EdgeS002G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G039082F00AtanMagnitude = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (3636693877683934460781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373593275858934460780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (3636693877683934460781 : Int) = (263100601825000000000 : Int) * 1 * (3636693877683934460781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082F00AtanMagnitude) = N3.frac (263100601825000000000) (3636693877683934460781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082F00AtanReduced = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hInt14 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 3636693877683934460781 = (263100601825000000000 : Int) * 3636693877683934460781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082F00AtanMagnitude) = q11EdgeS002G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082F00AtanIndex_exact : atIdx q11EdgeS002G039082F00AtanReduced = q11EdgeS002G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G039082F00AtanReduced = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3636693877683934460781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3636693877683934460780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 3636693877683934460781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531889063083934460780 rfl
  have hBridge13 : q11EdgeS002G039082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082F00AtanIndex]
theorem q11EdgeS002G039082F00AtanRatio_exact : (q11EdgeS002G039082F00AtanReduced - (q11EdgeS002G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082F00AtanReduced * ((q11EdgeS002G039082F00AtanIndex : Rat) / 4)) = q11EdgeS002G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G039082F00AtanReduced = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 3636693877683934460781) * (3636693877683934460781 : Int) = (263100601825000000000 : Int) * 3636693877683934460781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082F00AtanReduced - ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (3636693877683934460781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3636693877683934460781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082F00AtanReduced * ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082F00AtanReduced * ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (3636693877683934460781 : Int) = (263100601825000000000 : Int) * 3636693877683934460781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F00AtanReduced - ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F00AtanReduced * ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (3636693877683934460781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082F00AtanRatio = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hInt35 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3636693877683934460781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 3636693877683934460781 = (263100601825000000000 : Int) * 3636693877683934460781 := rfl
  have hBridge38 : ((q11EdgeS002G039082F00AtanReduced - ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F00AtanReduced * ((q11EdgeS002G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082F00AtanDown_exact : rdn q11EdgeS002G039082F00AtanRatio = q11EdgeS002G039082F00AtanDown := by
  have hBridge1 : q11EdgeS002G039082F00AtanRatio = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hInt2 : 0 < (3636693877683934460781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79545372998 : Int) * 3636693877683934460781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539431256189352608562 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((79545372998 : Int)+1) * 3636693877683934460781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097262621494581852218 rfl
  have hBridge5 : (rdn q11EdgeS002G039082F00AtanRatio) = N3.frac (79545372998) 1099511627776 := root129_rdn_cert (79545372998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79545372998 : Int) * 549755813888 = (39772686499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082F00AtanRatio) = q11EdgeS002G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082F00AtanUp_exact : rup q11EdgeS002G039082F00AtanRatio = q11EdgeS002G039082F00AtanUp := by
  have hBridge1 : q11EdgeS002G039082F00AtanRatio = N3.frac (263100601825000000000) (3636693877683934460781) := rfl
  have hInt2 : 0 < (3636693877683934460781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79545372999 : Int)-1) * 3636693877683934460781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539431256189352608561 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (79545372999 : Int) * 3636693877683934460781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097262621494581852219 rfl
  have hBridge5 : (rup q11EdgeS002G039082F00AtanRatio) = N3.frac (79545372999) 1099511627776 := root129_rup_cert (79545372999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F00AtanUp = N3.frac (79545372999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79545372999 : Int) * 1099511627776 = (79545372999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082F00AtanRatio) = q11EdgeS002G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082F00AtanH0 : Rat := ((1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G039082F00AtanH1 : Rat := ((1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G039082F00AtanH2 : Rat := ((2722915195262368993255871953070447848251163532836943178847853975387346331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G039082F00AtanH3 : Rat := ((9006386108220247896537196877900330523330535241839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G039082F00AtanH4 : Rat := ((3310309204618100598548975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F00AtanP1 : Rat := ((1581866591347736877001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G039082F00AtanP2 : Rat := ((2502301912822107977494037282808408602754001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G039082F00AtanP3 : Rat := ((3958307797358829788270785865946425141396400607625009315597631001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G039082F00AtanP4 : Rat := ((6261514862913180472583426449400867664205638522703516283885487206337240193201721508001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G039082F00AtanP5 : Rat := ((9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G039082F00AtanP6 : Rat := ((15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G039082F00AtanH6_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 6 0 = q11EdgeS002G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082F00AtanH5_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 5 1 = q11EdgeS002G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1581866591347736877001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH6)) = q11EdgeS002G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 5 0 q11EdgeS002G039082F00AtanH6 q11EdgeS002G039082F00AtanH5 q11EdgeS002G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51bb155cb1f3d32d : q11EdgeS002G039082F00AtanH4 = N3.frac (3310309204618100598548975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanH4_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 4 2 = q11EdgeS002G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH4 = N3.frac (3310309204618100598548975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51bb155cb1f3d32d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1581866591347736877001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1581866591347736877001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH5) = N3.frac (-1581866591347736877001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1581866591347736877001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310309204618100598548975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH5)) = N3.frac (3310309204618100598548975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310309204618100598548975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310309204618100598548975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH5)) = q11EdgeS002G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 4 1 q11EdgeS002G039082F00AtanH5 q11EdgeS002G039082F00AtanH4 q11EdgeS002G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35a53d51628e8083 : q11EdgeS002G039082F00AtanH3 = N3.frac (9006386108220247896537196877900330523330535241839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanH3_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 3 3 = q11EdgeS002G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH3 = N3.frac (9006386108220247896537196877900330523330535241839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35a53d51628e8083
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH4 = N3.frac (3310309204618100598548975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51bb155cb1f3d32d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1581866591347736877001 : Int) * (3310309204618100598548975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5236467537816272835443289218810094398649623975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH4) = N3.frac (-5236467537816272835443289218810094398649623975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5236467537816272835443289218810094398649623975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006386108220247896537196877900330523330535241839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH4)) = N3.frac (9006386108220247896537196877900330523330535241839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006386108220247896537196877900330523330535241839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006386108220247896537196877900330523330535241839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH4)) = q11EdgeS002G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 3 2 q11EdgeS002G039082F00AtanH4 q11EdgeS002G039082F00AtanH3 q11EdgeS002G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a362394f421c54e9 : q11EdgeS002G039082F00AtanH2 = N3.frac (2722915195262368993255871953070447848251163532836943178847853975387346331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanH2_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 2 4 = q11EdgeS002G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH2 = N3.frac (2722915195262368993255871953070447848251163532836943178847853975387346331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a362394f421c54e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH3 = N3.frac (9006386108220247896537196877900330523330535241839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35a53d51628e8083
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1581866591347736877001 : Int) * (9006386108220247896537196877900330523330535241839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2035271613338853313658273678250846183895124028505979399301123447434977 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH3) = N3.frac (-2035271613338853313658273678250846183895124028505979399301123447434977) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2035271613338853313658273678250846183895124028505979399301123447434977 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2722915195262368993255871953070447848251163532836943178847853975387346331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH3)) = N3.frac (2722915195262368993255871953070447848251163532836943178847853975387346331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2722915195262368993255871953070447848251163532836943178847853975387346331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2722915195262368993255871953070447848251163532836943178847853975387346331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH3)) = q11EdgeS002G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 2 3 q11EdgeS002G039082F00AtanH3 q11EdgeS002G039082F00AtanH2 q11EdgeS002G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3df3e5e7e674e9c4 : q11EdgeS002G039082F00AtanH1 = N3.frac (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanH1_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 1 5 = q11EdgeS002G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH1 = N3.frac (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3df3e5e7e674e9c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH2 = N3.frac (2722915195262368993255871953070447848251163532836943178847853975387346331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a362394f421c54e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1581866591347736877001 : Int) * (2722915195262368993255871953070447848251163532836943178847853975387346331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4307288578458641016284872461667754664422217337167591831558014810483621587887406153434735633331 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH2) = N3.frac (-4307288578458641016284872461667754664422217337167591831558014810483621587887406153434735633331) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4307288578458641016284872461667754664422217337167591831558014810483621587887406153434735633331 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH2)) = N3.frac (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH2)) = q11EdgeS002G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 1 4 q11EdgeS002G039082F00AtanH2 q11EdgeS002G039082F00AtanH1 q11EdgeS002G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5619a2bc6ed590e : q11EdgeS002G039082F00AtanH0 = N3.frac (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanH0_exact : hsum (-q11EdgeS002G039082F00AtanDown ^ 2) 0 6 = q11EdgeS002G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge8 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (-1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F00AtanH0 = N3.frac (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5619a2bc6ed590e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F00AtanH1 = N3.frac (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3df3e5e7e674e9c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1581866591347736877001 : Int) * (1372403105667440435527381461592926381700602181838018763798371146481181436044166073353552546962509 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2170958622717201951394523340546078803012243402756339134197202943809432382815743454880494831056312962246311268291355509 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH1) = N3.frac (-2170958622717201951394523340546078803012243402756339134197202943809432382815743454880494831056312962246311268291355509) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2170958622717201951394523340546078803012243402756339134197202943809432382815743454880494831056312962246311268291355509 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH1)) = N3.frac (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F00AtanDown ^ 2)) * q11EdgeS002G039082F00AtanH1)) = q11EdgeS002G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F00AtanDown ^ 2) 0 5 q11EdgeS002G039082F00AtanH1 q11EdgeS002G039082F00AtanH0 q11EdgeS002G039082F00AtanH1_exact hBridge33
theorem q11EdgeS002G039082F00AtanP0_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a6fa12f9b9c7f7a : q11EdgeS002G039082F00AtanP1 = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP1_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP1 = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a6fa12f9b9c7f7a
  have hBridge2 : q11EdgeS002G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP0 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1581866591347736877001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1581866591347736877001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP0 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 0 q11EdgeS002G039082F00AtanP0 q11EdgeS002G039082F00AtanP1 q11EdgeS002G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_611a70f053df00c2 : q11EdgeS002G039082F00AtanP2 = N3.frac (2502301912822107977494037282808408602754001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP2_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP2 = N3.frac (2502301912822107977494037282808408602754001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_611a70f053df00c2
  have hBridge2 : q11EdgeS002G039082F00AtanP1 = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a6fa12f9b9c7f7a
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1581866591347736877001 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2502301912822107977494037282808408602754001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP1 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (2502301912822107977494037282808408602754001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2502301912822107977494037282808408602754001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2502301912822107977494037282808408602754001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP1 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 1 q11EdgeS002G039082F00AtanP1 q11EdgeS002G039082F00AtanP2 q11EdgeS002G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2300ca00b2e75efc : q11EdgeS002G039082F00AtanP3 = N3.frac (3958307797358829788270785865946425141396400607625009315597631001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP3_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP3 = N3.frac (3958307797358829788270785865946425141396400607625009315597631001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2300ca00b2e75efc
  have hBridge2 : q11EdgeS002G039082F00AtanP2 = N3.frac (2502301912822107977494037282808408602754001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_611a70f053df00c2
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2502301912822107977494037282808408602754001 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3958307797358829788270785865946425141396400607625009315597631001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP2 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (3958307797358829788270785865946425141396400607625009315597631001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3958307797358829788270785865946425141396400607625009315597631001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3958307797358829788270785865946425141396400607625009315597631001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP2 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 2 q11EdgeS002G039082F00AtanP2 q11EdgeS002G039082F00AtanP3 q11EdgeS002G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2dc0b8fc939d8a6 : q11EdgeS002G039082F00AtanP4 = N3.frac (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP4_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP4 = N3.frac (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2dc0b8fc939d8a6
  have hBridge2 : q11EdgeS002G039082F00AtanP3 = N3.frac (3958307797358829788270785865946425141396400607625009315597631001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2300ca00b2e75efc
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3958307797358829788270785865946425141396400607625009315597631001 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP3 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP3 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 3 q11EdgeS002G039082F00AtanP3 q11EdgeS002G039082F00AtanP4 q11EdgeS002G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5cf298b21986807 : q11EdgeS002G039082F00AtanP5 = N3.frac (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP5_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP5 = N3.frac (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5cf298b21986807
  have hBridge2 : q11EdgeS002G039082F00AtanP4 = N3.frac (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2dc0b8fc939d8a6
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6261514862913180472583426449400867664205638522703516283885487206337240193201721508001 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP4 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP4 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 4 q11EdgeS002G039082F00AtanP4 q11EdgeS002G039082F00AtanP5 q11EdgeS002G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17eb8d1666364b56 : q11EdgeS002G039082F00AtanP6 = N3.frac (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanP6_exact : (q11EdgeS002G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G039082F00AtanP6 = N3.frac (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17eb8d1666364b56
  have hBridge2 : q11EdgeS002G039082F00AtanP5 = N3.frac (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5cf298b21986807
  have hBridge3 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39772686499 : Int) * (39772686499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1581866591347736877001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F00AtanDown ^ 2) = (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanDown) := pow_two q11EdgeS002G039082F00AtanDown
  have hBridge10 : (q11EdgeS002G039082F00AtanDown ^ 2) = N3.frac (1581866591347736877001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9904881172869664746858087775149442540365545801977841701042943869462492003807240577982101603000199974385001 : Int) * (1581866591347736877001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F00AtanP5 * (q11EdgeS002G039082F00AtanDown ^ 2)) = N3.frac (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F00AtanP5 * (q11EdgeS002G039082F00AtanDown ^ 2)) = q11EdgeS002G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F00AtanDown ^ 2) 5 q11EdgeS002G039082F00AtanP5 q11EdgeS002G039082F00AtanP6 q11EdgeS002G039082F00AtanP5_exact hBridge19
def q11EdgeS002G039082F00AtanSeries : QI := ⟨((14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Rat) / (495 * 2 ^ 507)), ((14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS002G039082F00AtanShifted : QI := ⟨((14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Rat) / (495 * 2 ^ 507)), ((14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS002G039082F00AtanPositive : QI := ⟨((5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Rat) / (9441375732421875 * 2 ^ 507)), ((5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Rat) / (9441375732421875 * 2 ^ 507))⟩
def q11EdgeS002G039082F00AtanValue : QI := ⟨((823850899009 : Rat) / 549755813888), ((411925449505 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_56ebbf25f3b6e6c1 : q11EdgeS002G039082F00AtanSeries.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb8c87075a5f84cc : q11EdgeS002G039082F00AtanSeries.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanSeries_exact : atser q11EdgeS002G039082F00AtanRatio = q11EdgeS002G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082F00AtanRatio q11EdgeS002G039082F00AtanDown q11EdgeS002G039082F00AtanUp q11EdgeS002G039082F00AtanH0 q11EdgeS002G039082F00AtanP6 q11EdgeS002G039082F00AtanSeries
    q11EdgeS002G039082F00AtanDown_exact q11EdgeS002G039082F00AtanUp_exact q11EdgeS002G039082F00AtanH0_exact q11EdgeS002G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00AtanDown = N3.frac (39772686499) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082F00AtanUp = N3.frac (79545372999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F00AtanH0 = N3.frac (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5619a2bc6ed590e
  have hBridge7 : q11EdgeS002G039082F00AtanP6 = N3.frac (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17eb8d1666364b56
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39772686499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39772686499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (39772686499 : Int) * (1246084597679059899493605467032003606541913896685589011306404732102695033338215888714723460123697814538507663464628575371 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (49560132054721792399601619095456359442828886916327406917849001840730570633965213977831368224980360938251509662287668503707775616129 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) = N3.frac (49560132054721792399601619095456359442828886916327406917849001840730570633965213977831368224980360938251509662287668503707775616129) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39772686499 : Int) * (15668200618631710706544980497936719856747629276681860287287043405514000014181544256120281162332539919700654324472711443356262001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (623166431208276888271475296786506075202811648982941760166385652592113650519524113770366104705187437812656758372421775717098404934279424499 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) = N3.frac (623166431208276888271475296786506075202811648982941760166385652592113650519524113770366104705187437812656758372421775717098404934279424499) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (623166431208276888271475296786506075202811648982941760166385652592113650519524113770366104705187437812656758372421775717098404934279424499 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (47935879323713606790113484368192775015600896075610904628183511737854896193809547213105084977322110600973596797878598132084492687252263423 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat)) = N3.frac (47935879323713606790113484368192775015600896075610904628183511737854896193809547213105084977322110600973596797878598132084492687252263423) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((49560132054721792399601619095456359442828886916327406917849001840730570633965213977831368224980360938251509662287668503707775616129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (47935879323713606790113484368192775015600896075610904628183511737854896193809547213105084977322110600973596797878598132084492687252263423 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) - ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat))) = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((49560132054721792399601619095456359442828886916327406917849001840730570633965213977831368224980360938251509662287668503707775616129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (47935879323713606790113484368192775015600896075610904628183511737854896193809547213105084977322110600973596797878598132084492687252263423 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (14978630816115973417500044366970975121540846784405008711175488313183179307767158346884236419529302040919534885397411185270668425779166279884892815105772561 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) + ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat))) = N3.frac (14978630816115973417500044366970975121540846784405008711175488313183179307767158346884236419529302040919534885397411185270668425779166279884892815105772561) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79545372999 : Int) * 549755813888 - (39772686499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G039082F00AtanUp - q11EdgeS002G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((14978630816115973417500044366970975121540846784405008711175488313183179307767158346884236419529302040919534885397411185270668425779166279884892815105772561 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 507 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * ((495 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) + ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F00AtanUp - q11EdgeS002G039082F00AtanDown)) = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082F00AtanSeries.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56ebbf25f3b6e6c1
  have hBridge52 : q11EdgeS002G039082F00AtanSeries.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb8c87075a5f84cc
  have hInt53 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) - ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat))) = q11EdgeS002G039082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanH0) + ((q11EdgeS002G039082F00AtanDown * q11EdgeS002G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F00AtanUp - q11EdgeS002G039082F00AtanDown)) = q11EdgeS002G039082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e10963f4dc4fe5a2 : q11EdgeS002G039082F00AtanShifted.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d1f5f3fc233bf4a : q11EdgeS002G039082F00AtanShifted.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanShifted_exact : atanS q11EdgeS002G039082F00AtanReduced = q11EdgeS002G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082F00AtanReduced q11EdgeS002G039082F00AtanRatio q11EdgeS002G039082F00AtanIndex q11EdgeS002G039082F00AtanSeries q11EdgeS002G039082F00AtanShifted
    q11EdgeS002G039082F00AtanIndex_exact q11EdgeS002G039082F00AtanRatio_exact q11EdgeS002G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00AtanSeries.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56ebbf25f3b6e6c1
  have hBridge5 : q11EdgeS002G039082F00AtanSeries.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb8c87075a5f84cc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082F00AtanSeries.lo) = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082F00AtanSeries.hi) = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082F00AtanShifted.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10963f4dc4fe5a2
  have hBridge17 : q11EdgeS002G039082F00AtanShifted.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d1f5f3fc233bf4a
  have hInt18 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082F00AtanSeries.lo) = q11EdgeS002G039082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082F00AtanSeries.hi) = q11EdgeS002G039082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32a0705a2d9fbe89 : q11EdgeS002G039082F00AtanPositive.lo = N3.frac (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2978000673261626 : q11EdgeS002G039082F00AtanPositive.hi = N3.frac (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F00AtanPositive_exact : atanP q11EdgeS002G039082F00AtanMagnitude = q11EdgeS002G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082F00AtanMagnitude q11EdgeS002G039082F00AtanReduced q11EdgeS002G039082F00AtanShifted q11EdgeS002G039082F00AtanPositive
    q11EdgeS002G039082F00AtanReduced_exact q11EdgeS002G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00AtanMagnitude = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (3636693877683934460781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373593275858934460780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082F00AtanShifted.lo = N3.frac (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10963f4dc4fe5a2
  have hBridge24 : q11EdgeS002G039082F00AtanShifted.hi = N3.frac (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d1f5f3fc233bf4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (14978630816304604463936374463959975442432889914452073662422944455721665964873427757372003018889598857449860633166468110429981936317892689548131059884411921 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Int) * 100000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F00AtanShifted.hi) = N3.frac (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (14978630816115925960979513890500252909191322273557743266288373458387597406090537870537004548077561066885407336507916221409838525967015516237132435364983791 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Int) * 200000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F00AtanShifted.lo) = N3.frac (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082F00AtanPositive.lo = N3.frac (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32a0705a2d9fbe89
  have hBridge46 : q11EdgeS002G039082F00AtanPositive.hi = N3.frac (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2978000673261626
  have hInt47 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F00AtanShifted.hi) = q11EdgeS002G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F00AtanShifted.lo) = q11EdgeS002G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082F00AtanValue_exact : atanI q11EdgeS002G039082F00AtanArgument = q11EdgeS002G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082F00AtanArgument q11EdgeS002G039082F00AtanMagnitude q11EdgeS002G039082F00AtanPositive q11EdgeS002G039082F00AtanValue
    q11EdgeS002G039082F00AtanMagnitude_exact q11EdgeS002G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00AtanArgument = N3.frac (3636693877683934460781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (3636693877683934460781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636693877683934460781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F00AtanPositive.lo = N3.frac (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32a0705a2d9fbe89
  have hBridge10 : q11EdgeS002G039082F00AtanPositive.hi = N3.frac (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2978000673261626
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1647701798018 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) ≤ (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1461880187610353647892759588400848340570321297024227385201261036742020366489400264788059450934361454583895300987186895020983582296831453968138559795099623540673222803456 rfl
  have hInt13 : (5928186690811684800063581732330186500048015095557270949398475360382054581391247799510361249805681483064380901390977663060275285235295735321927940805277068524341938994931 : Int) * 1099511627776 < ((1647701798018 : Int)+1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2493999575350071707714000421193052002074302269360824057167462662495250700943006729028392442867695571269837386129859577512128092483962661171992351232100376459326777196543 rfl
  have hBridge14 : (rdn q11EdgeS002G039082F00AtanPositive.lo) = N3.frac (1647701798018) 1099511627776 := root129_rdn_cert (1647701798018 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1647701798020 : Int)-1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) < (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1462875444727467933101811456195810341783819232092825335697894336352960457314701206579448695834816970286404755661933070017710923412713670892787393223734145166925723860991 rfl
  have hInt17 : (5928186690815283556929919903679544491794187926841780871570197833479293341082318291153272276903632202698465092940419922391130546310935235058841977582643031936041128706317 : Int) * 1099511627776 ≤ (1647701798020 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2493004318232957422504948553398090000860804334292226106670829362884310610117705787237003197967240055567327931455113402515400751368080444247343517803465854833074276139008 rfl
  have hBridge18 : (rup q11EdgeS002G039082F00AtanPositive.hi) = N3.frac (1647701798020) 1099511627776 := root129_rup_cert (1647701798020 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082F00AtanValue.lo = N3.frac (823850899009) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082F00AtanValue.hi = N3.frac (411925449505) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647701798018 : Int) * 549755813888 = (823850899009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082F00AtanPositive.lo) = q11EdgeS002G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647701798020 : Int) * 274877906944 = (411925449505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082F00AtanPositive.hi) = q11EdgeS002G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082F00 : EV := ⟨⟨((540981779517 : Rat) / 1099511627776), ((540981779521 : Rat) / 1099511627776)⟩, ⟨((1167823300329 : Rat) / 1099511627776), ((583911650165 : Rat) / 549755813888)⟩, ⟨((823850899009 : Rat) / 549755813888), ((411925449505 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G039082F00AtU_exact : edge q11EdgeS002G039082F00U q11EdgeS002G039082Y = q11EdgeS002G039082F00 := by
  refine q11Edge082_exact q11EdgeS002G039082F00U q11EdgeS002G039082Y q11EdgeS002G039082F00LogArgument q11EdgeS002G039082F00AtanArgument q11EdgeS002G039082F00LogValue q11EdgeS002G039082F00AtanValue q11EdgeS002G039082F00
    q11EdgeS002G039082F00LogArgument_exact q11EdgeS002G039082F00AtanArgument_exact q11EdgeS002G039082F00LogValue_exact q11EdgeS002G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F00U = N3.frac (3636693877683934460781) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (3636693877683934460781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636693877683934460781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082F00LogValue.lo = N3.frac (1167823300329) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G039082F00LogValue.hi = N3.frac (583911650165) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1167823300329 : Int) * (1099511627776 : Int) = (1167823300329 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) = N3.frac (1167823300329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (583911650165 : Int) * (549755813888 : Int) = (583911650165 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) = N3.frac (583911650165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082F00AtanValue.lo = N3.frac (823850899009) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082F00AtanValue.hi = N3.frac (411925449505) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1167823300329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68311672553 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (68311672553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3636693877683934460781 : Int) * (68311672553 : Int) * (1386000345083259633554654494720000 : Int) = (248428641347844764913584292643893 : Int) * 1260559970508674845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (248428641347844764913584292643893) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (823850899009 : Int) * (2165625539192593177429147648 : Int) = (677361460447922487785703125 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.lo) = N3.frac (677361460447922487785703125) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248428641347844764913584292643893 : Int) * 2165625539192593177429147648 + (677361460447922487785703125 : Int) * 1386000345083259633554654494720000) * (1386000345083259633554654494720000 : Int) = (681939976034515157096434292643893 : Int) * 1386000345083259633554654494720000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.lo)) = N3.frac (681939976034515157096434292643893) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((583911650165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34155836277 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (34155836277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3636693877683934460781 : Int) * (34155836277 : Int) * (693000172541629816777327247360000 : Int) = (124214320675740729395634113552337 : Int) * 1260559970508674845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (124214320675740729395634113552337) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37338371365389537541881856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (411925449505 : Int) * (37338371365389537541881856 : Int) = (11678645869805942709765625 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.hi) = N3.frac (11678645869805942709765625) (37338371365389537541881856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37338371365389537541881856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((124214320675740729395634113552337 : Int) * 37338371365389537541881856 + (11678645869805942709765625 : Int) * 693000172541629816777327247360000) * (693000172541629816777327247360000 : Int) = (340969988019339026088884113552337 : Int) * 693000172541629816777327247360000 * 37338371365389537541881856 := rfl
  have hBridge77 : ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.hi)) = N3.frac (340969988019339026088884113552337) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386000345083259633554654494720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (540981779517 : Int) * 1386000345083259633554654494720000 ≤ (681939976034515157096434292643893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 918311850714514078585854485331968 rfl
  have hInt80 : (681939976034515157096434292643893 : Int) * 1099511627776 < ((540981779517 : Int)+1) * 1386000345083259633554654494720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467688494368745554968800009388031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.lo))) = N3.frac (540981779517) 1099511627776 := root129_rdn_cert (540981779517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693000172541629816777327247360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((540981779521 : Int)-1) * 693000172541629816777327247360000 < (340969988019339026088884113552337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668731181301456685160854571712511 rfl
  have hInt84 : (340969988019339026088884113552337 : Int) * 1099511627776 ≤ (540981779521 : Int) * 693000172541629816777327247360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24268991240173131616472675647488 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.hi))) = N3.frac (540981779521) 1099511627776 := root129_rup_cert (540981779521 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082F00.g.lo = N3.frac (540981779517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (540981779517 : Int) * 1099511627776 = (540981779517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.lo))) = q11EdgeS002G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082F00.g.hi = N3.frac (540981779521) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (540981779521 : Int) * 1099511627776 = (540981779521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F00AtanValue.hi))) = q11EdgeS002G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082F00.l.lo = N3.frac (1167823300329) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1167823300329 : Int) * 1099511627776 = (1167823300329 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.lo) = q11EdgeS002G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082F00.l.hi = N3.frac (583911650165) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (583911650165 : Int) * 549755813888 = (583911650165 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F00LogValue.hi) = q11EdgeS002G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082F00.a.lo = N3.frac (823850899009) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823850899009 : Int) * 549755813888 = (823850899009 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082F00AtanValue.lo = q11EdgeS002G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082F00.a.hi = N3.frac (411925449505) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411925449505 : Int) * 274877906944 = (411925449505 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G039082F00AtanValue.hi = q11EdgeS002G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082F00_exact : edge (q11EdgeS002G039082X + frequencyEdge 0) q11EdgeS002G039082Y = q11EdgeS002G039082F00 := by
  rw [q11EdgeS002G039082F00U_exact]
  exact q11EdgeS002G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
