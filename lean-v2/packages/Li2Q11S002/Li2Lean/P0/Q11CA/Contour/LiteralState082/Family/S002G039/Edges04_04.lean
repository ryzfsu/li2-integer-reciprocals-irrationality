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
def q11EdgeS002G039082P04U : Rat := ((2060993914548090904531 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082P04LogArgument : Rat := ((4316917842484940626745320688297609756329961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082P04AtanArgument : Rat := ((2060993914548090904531 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082P04U_exact : q11EdgeS002G039082X - pinnedEdge 4 = q11EdgeS002G039082P04U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (24 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (2060993914548090904531 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 4) = N3.frac (2060993914548090904531) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P04U = N3.frac (2060993914548090904531) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2060993914548090904531 : Int) * 1260559970508674845000 = (2060993914548090904531 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 4) = q11EdgeS002G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P04LogArgument_exact : q11EdgeS002G039082P04U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P04LogArgument := by
  have hBridge1 : q11EdgeS002G039082P04U = N3.frac (2060993914548090904531) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2060993914548090904531 : Int) * (2060993914548090904531 : Int) * (1589011439248831194964659397935774025000000 : Int) = (4247695915804263433414695688297609756329961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082P04U * q11EdgeS002G039082P04U) = N3.frac (4247695915804263433414695688297609756329961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04U ^ 2) = (q11EdgeS002G039082P04U * q11EdgeS002G039082P04U) := pow_two q11EdgeS002G039082P04U
  have hBridge8 : (q11EdgeS002G039082P04U ^ 2) = N3.frac (4247695915804263433414695688297609756329961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4247695915804263433414695688297609756329961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P04U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P04LogArgument = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 = (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P04U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P04AtanArgument_exact : q11EdgeS002G039082P04U / q11EdgeS002G039082Y = q11EdgeS002G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P04U = N3.frac (2060993914548090904531) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2060993914548090904531 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (2060993914548090904531 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P04U / q11EdgeS002G039082Y) = N3.frac (2060993914548090904531) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P04AtanArgument = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2060993914548090904531 : Int) * 263100601825000000000 = (2060993914548090904531 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P04U / q11EdgeS002G039082Y) = q11EdgeS002G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P04LogK : Int := 2
def q11EdgeS002G039082P04LogDown : Rat := ((746769539653 : Rat) / 1099511627776)
def q11EdgeS002G039082P04LogUp : Rat := ((373384769827 : Rat) / 549755813888)
def q11EdgeS002G039082P04LogY : Rat := ((-352742088123 : Rat) / 1846281167429)
theorem q11EdgeS002G039082P04LogK_exact : logRed q11EdgeS002G039082P04LogArgument = q11EdgeS002G039082P04LogK := by
  have hBridge1 : q11EdgeS002G039082P04LogArgument = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (187359888493131697375021617439302139295641 : Int) * 4316917842484940626745320688297609756329961 + (-509006559439458151173572366518496560426069 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P04LogArgument.num = (4316917842484940626745320688297609756329961 : Int) ∧ q11EdgeS002G039082P04LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (187359888493131697375021617439302139295641) (-509006559439458151173572366518496560426069) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4316917842484940626745320688297609756329961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4316917842484940626745320688297609756329961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4316917842484940626745320688297609756329961 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4316917842484940626745320688297609756329961 : Int) * 1 * (3178022878497662389929318795871548050000000 : Int) = (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P04LogArgument / pow2z (1 : Int)) = N3.frac (4316917842484940626745320688297609756329961) (3178022878497662389929318795871548050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3178022878497662389929318795871548050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3178022878497662389929318795871548049999999 rfl
  have hInt41 : (4 : Int) * 3178022878497662389929318795871548050000000 < (4316917842484940626745320688297609756329961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238662013464172320518686881406637068989882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4316917842484940626745320688297609756329961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G039082P04LogDown_exact : rdn (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK) = q11EdgeS002G039082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogArgument = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316917842484940626745320688297609756329961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK) = N3.frac (4316917842484940626745320688297609756329961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746769539653 : Int) * 6356045756995324779858637591743096100000000 ≤ (4316917842484940626745320688297609756329961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1072446951202830179481189074434485568596736 rfl
  have hInt18 : (4316917842484940626745320688297609756329961 : Int) * 1099511627776 < ((746769539653 : Int)+1) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5283598805792494600377448517308610531403263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK)) = N3.frac (746769539653) 1099511627776 := root129_rdn_cert (746769539653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P04LogDown = N3.frac (746769539653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746769539653 : Int) * 1099511627776 = (746769539653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK)) = q11EdgeS002G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P04LogUp_exact : rup (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK) = q11EdgeS002G039082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogArgument = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4316917842484940626745320688297609756329961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (4316917842484940626745320688297609756329961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK) = N3.frac (4316917842484940626745320688297609756329961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746769539654 : Int)-1) * 6356045756995324779858637591743096100000000 < (4316917842484940626745320688297609756329961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072446951202830179481189074434485568596735 rfl
  have hInt18 : (4316917842484940626745320688297609756329961 : Int) * 1099511627776 ≤ (746769539654 : Int) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5283598805792494600377448517308610531403264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK)) = N3.frac (746769539654) 1099511627776 := root129_rup_cert (746769539654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P04LogUp = N3.frac (373384769827) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746769539654 : Int) * 549755813888 = (373384769827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P04LogArgument / pow2z q11EdgeS002G039082P04LogK)) = q11EdgeS002G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P04LogY_exact : logCoordinate q11EdgeS002G039082P04LogDown = q11EdgeS002G039082P04LogY := by
  have hBridge1 : q11EdgeS002G039082P04LogDown = N3.frac (746769539653) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((746769539653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-352742088123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P04LogDown - (1 : Rat)) = N3.frac (-352742088123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((746769539653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1846281167429 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P04LogDown + (1 : Rat)) = N3.frac (1846281167429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-352742088123 : Int) * 1099511627776 * (1846281167429 : Int) = (-352742088123 : Int) * 1099511627776 * (1846281167429 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P04LogDown - (1 : Rat)) / (q11EdgeS002G039082P04LogDown + (1 : Rat))) = N3.frac (-352742088123) (1846281167429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P04LogDown = ((q11EdgeS002G039082P04LogDown - (1 : Rat)) / (q11EdgeS002G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P04LogDown = N3.frac (-352742088123) (1846281167429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt23 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-352742088123 : Int) * 1846281167429 = (-352742088123 : Int) * 1846281167429 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P04LogDown = q11EdgeS002G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P04LogH0 : Rat := ((179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812 : Rat) / 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385)
def q11EdgeS002G039082P04LogH1 : Rat := ((53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289 : Rat) / 155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955)
def q11EdgeS002G039082P04LogH2 : Rat := ((3131688552861325629497209386996771106618139598268497856042256143452696164192 : Rat) / 15249224853764214930404925155949804444016304883682970347604293741039207384585)
def q11EdgeS002G039082P04LogH3 : Rat := ((131552789637899223921734445544880917955398885453895 : Rat) / 894709573427562809642965512885128686992407087709437)
def q11EdgeS002G039082P04LogH4 : Rat := ((38616138467833271114138612 : Rat) / 337466660771096121916534059)
def q11EdgeS002G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P04LogP1 : Rat := ((124426980733374297663129 : Rat) / 3408754149202991130470041)
def q11EdgeS002G039082P04LogP2 : Rat := ((15482073534423498673526258113727737830366070641 : Rat) / 11619604849708607917441110556949723207693598541681)
def q11EdgeS002G039082P04LogP3 : Rat := ((1926387665380396785657628828578111267536622261769477548708536435095689 : Rat) / 39608376243543415403649156249220271283159233464111611292478685041660278921)
def q11EdgeS002G039082P04LogP4 : Rat := ((239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881 : Rat) / 135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761)
def q11EdgeS002G039082P04LogP5 : Rat := ((29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649 : Rat) / 460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201)
def q11EdgeS002G039082P04LogP6 : Rat := ((3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721 : Rat) / 1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241)
theorem q11EdgeS002G039082P04LogH6_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 6 0 = q11EdgeS002G039082P04LogH6 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P04LogH5_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 5 1 = q11EdgeS002G039082P04LogH5 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3408754149202991130470041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH6)) = q11EdgeS002G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 5 0 q11EdgeS002G039082P04LogH6 q11EdgeS002G039082P04LogH5 q11EdgeS002G039082P04LogH6_exact hBridge32
theorem q11EdgeS002G039082P04LogH4_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 4 2 = q11EdgeS002G039082P04LogH4 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH4 = N3.frac (38616138467833271114138612) (337466660771096121916534059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37496295641232902435170451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (1 : Int) * (37496295641232902435170451 : Int) = (124426980733374297663129 : Int) * 3408754149202991130470041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH5) = N3.frac (124426980733374297663129) (37496295641232902435170451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37496295641232902435170451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337466660771096121916534059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37496295641232902435170451 + (124426980733374297663129 : Int) * 9) * (337466660771096121916534059 : Int) = (38616138467833271114138612 : Int) * 9 * 37496295641232902435170451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH5)) = N3.frac (38616138467833271114138612) (337466660771096121916534059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337466660771096121916534059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337466660771096121916534059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38616138467833271114138612 : Int) * 337466660771096121916534059 = (38616138467833271114138612 : Int) * 337466660771096121916534059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH5)) = q11EdgeS002G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 4 1 q11EdgeS002G039082P04LogH5 q11EdgeS002G039082P04LogH4 q11EdgeS002G039082P04LogH5_exact hBridge32
theorem q11EdgeS002G039082P04LogH3_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 3 3 = q11EdgeS002G039082P04LogH3 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH3 = N3.frac (131552789637899223921734445544880917955398885453895) (894709573427562809642965512885128686992407087709437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH4 = N3.frac (38616138467833271114138612) (337466660771096121916534059) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337466660771096121916534059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127815653346794687091852216126446955284629583958491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (38616138467833271114138612 : Int) * (127815653346794687091852216126446955284629583958491 : Int) = (533876613014933832840318488347708952967043070772 : Int) * 3408754149202991130470041 * 337466660771096121916534059 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH4) = N3.frac (533876613014933832840318488347708952967043070772) (127815653346794687091852216126446955284629583958491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127815653346794687091852216126446955284629583958491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (894709573427562809642965512885128686992407087709437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127815653346794687091852216126446955284629583958491 + (533876613014933832840318488347708952967043070772 : Int) * 7) * (894709573427562809642965512885128686992407087709437 : Int) = (131552789637899223921734445544880917955398885453895 : Int) * 7 * 127815653346794687091852216126446955284629583958491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH4)) = N3.frac (131552789637899223921734445544880917955398885453895) (894709573427562809642965512885128686992407087709437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (894709573427562809642965512885128686992407087709437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (894709573427562809642965512885128686992407087709437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131552789637899223921734445544880917955398885453895 : Int) * 894709573427562809642965512885128686992407087709437 = (131552789637899223921734445544880917955398885453895 : Int) * 894709573427562809642965512885128686992407087709437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH4)) = q11EdgeS002G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 3 2 q11EdgeS002G039082P04LogH4 q11EdgeS002G039082P04LogH3 q11EdgeS002G039082P04LogH4_exact hBridge32
theorem q11EdgeS002G039082P04LogH2_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 2 4 = q11EdgeS002G039082P04LogH2 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH2 = N3.frac (3131688552861325629497209386996771106618139598268497856042256143452696164192) (15249224853764214930404925155949804444016304883682970347604293741039207384585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH3 = N3.frac (131552789637899223921734445544880917955398885453895) (894709573427562809642965512885128686992407087709437) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (894709573427562809642965512885128686992407087709437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3049844970752842986080985031189960888803260976736594069520858748207841476917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (131552789637899223921734445544880917955398885453895 : Int) * (3049844970752842986080985031189960888803260976736594069520858748207841476917 : Int) = (16368716421696528683244871161362043562975724306380757304279479048970937455 : Int) * 3408754149202991130470041 * 894709573427562809642965512885128686992407087709437 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH3) = N3.frac (16368716421696528683244871161362043562975724306380757304279479048970937455) (3049844970752842986080985031189960888803260976736594069520858748207841476917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3049844970752842986080985031189960888803260976736594069520858748207841476917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15249224853764214930404925155949804444016304883682970347604293741039207384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3049844970752842986080985031189960888803260976736594069520858748207841476917 + (16368716421696528683244871161362043562975724306380757304279479048970937455 : Int) * 5) * (15249224853764214930404925155949804444016304883682970347604293741039207384585 : Int) = (3131688552861325629497209386996771106618139598268497856042256143452696164192 : Int) * 5 * 3049844970752842986080985031189960888803260976736594069520858748207841476917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH3)) = N3.frac (3131688552861325629497209386996771106618139598268497856042256143452696164192) (15249224853764214930404925155949804444016304883682970347604293741039207384585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15249224853764214930404925155949804444016304883682970347604293741039207384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15249224853764214930404925155949804444016304883682970347604293741039207384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3131688552861325629497209386996771106618139598268497856042256143452696164192 : Int) * 15249224853764214930404925155949804444016304883682970347604293741039207384585 = (3131688552861325629497209386996771106618139598268497856042256143452696164192 : Int) * 15249224853764214930404925155949804444016304883682970347604293741039207384585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH3)) = q11EdgeS002G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 2 3 q11EdgeS002G039082P04LogH3 q11EdgeS002G039082P04LogH2 q11EdgeS002G039082P04LogH3_exact hBridge32
theorem q11EdgeS002G039082P04LogH1_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 1 5 = q11EdgeS002G039082P04LogH1 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH1 = N3.frac (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289) (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH2 = N3.frac (3131688552861325629497209386996771106618139598268497856042256143452696164192) (15249224853764214930404925155949804444016304883682970347604293741039207384585) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15249224853764214930404925155949804444016304883682970347604293741039207384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (3131688552861325629497209386996771106618139598268497856042256143452696164192 : Int) * (51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985 : Int) = (389666551229804999829272202842635899561166038606734419852415010397453272845992176480547527688476768 : Int) * 3408754149202991130470041 * 15249224853764214930404925155949804444016304883682970347604293741039207384585 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH2) = N3.frac (389666551229804999829272202842635899561166038606734419852415010397453272845992176480547527688476768) (51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985 + (389666551229804999829272202842635899561166038606734419852415010397453272845992176480547527688476768 : Int) * 3) * (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 : Int) = (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289 : Int) * 3 * 51980858492398143303602978517152320399353355948500981070473301176430045188379303308798063809307717985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH2)) = N3.frac (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289) (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289 : Int) * 155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 = (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289 : Int) * 155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH2)) = q11EdgeS002G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 1 4 q11EdgeS002G039082P04LogH2 q11EdgeS002G039082P04LogH1 q11EdgeS002G039082P04LogH2_exact hBridge32
theorem q11EdgeS002G039082P04LogH0_exact : hsum (q11EdgeS002G039082P04LogY ^ 2) 0 6 = q11EdgeS002G039082P04LogH0 := by
  have hBridge1 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt2 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge6 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge8 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P04LogH0 = N3.frac (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812) (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P04LogH1 = N3.frac (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289) (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955) := rfl
  have hInt19 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124426980733374297663129 : Int) * (53149858146087558303090795125680228098036854064321184330030546207622405006917279838239706392373148289 : Int) * (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) = (2204425458508271194669803652273244160128976496339613208048415503809239764159173209866244410281017709845853089463380428245427 : Int) * 3408754149202991130470041 * 155942575477194429910808935551456961198060067845502943211419903529290135565137909926394191427923153955 := rfl
  have hBridge23 : ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH1) = N3.frac (2204425458508271194669803652273244160128976496339613208048415503809239764159173209866244410281017709845853089463380428245427) (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 + (2204425458508271194669803652273244160128976496339613208048415503809239764159173209866244410281017709845853089463380428245427 : Int) * 1) * (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) = (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812 : Int) * 1 * 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH1)) = N3.frac (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812) (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812 : Int) * 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 = (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812 : Int) * 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P04LogY ^ 2) * q11EdgeS002G039082P04LogH1)) = q11EdgeS002G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 0 5 q11EdgeS002G039082P04LogH1 q11EdgeS002G039082P04LogH0 q11EdgeS002G039082P04LogH1_exact hBridge32
theorem q11EdgeS002G039082P04LogP0_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P04LogP0 := by
  have hBridge1 : q11EdgeS002G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P04LogP1_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P04LogP1 := by
  have hBridge1 : q11EdgeS002G039082P04LogP1 = N3.frac (124426980733374297663129) (3408754149202991130470041) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124426980733374297663129 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP0 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124426980733374297663129 : Int) * 3408754149202991130470041 = (124426980733374297663129 : Int) * 3408754149202991130470041 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP0 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 0 q11EdgeS002G039082P04LogP0 q11EdgeS002G039082P04LogP1 q11EdgeS002G039082P04LogP0_exact hBridge19
theorem q11EdgeS002G039082P04LogP2_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P04LogP2 := by
  have hBridge1 : q11EdgeS002G039082P04LogP2 = N3.frac (15482073534423498673526258113727737830366070641) (11619604849708607917441110556949723207693598541681) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP1 = N3.frac (124426980733374297663129) (3408754149202991130470041) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11619604849708607917441110556949723207693598541681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124426980733374297663129 : Int) * (124426980733374297663129 : Int) * (11619604849708607917441110556949723207693598541681 : Int) = (15482073534423498673526258113727737830366070641 : Int) * 3408754149202991130470041 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP1 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (15482073534423498673526258113727737830366070641) (11619604849708607917441110556949723207693598541681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11619604849708607917441110556949723207693598541681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11619604849708607917441110556949723207693598541681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15482073534423498673526258113727737830366070641 : Int) * 11619604849708607917441110556949723207693598541681 = (15482073534423498673526258113727737830366070641 : Int) * 11619604849708607917441110556949723207693598541681 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP1 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 1 q11EdgeS002G039082P04LogP1 q11EdgeS002G039082P04LogP2 q11EdgeS002G039082P04LogP1_exact hBridge19
theorem q11EdgeS002G039082P04LogP3_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P04LogP3 := by
  have hBridge1 : q11EdgeS002G039082P04LogP3 = N3.frac (1926387665380396785657628828578111267536622261769477548708536435095689) (39608376243543415403649156249220271283159233464111611292478685041660278921) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP2 = N3.frac (15482073534423498673526258113727737830366070641) (11619604849708607917441110556949723207693598541681) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (11619604849708607917441110556949723207693598541681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39608376243543415403649156249220271283159233464111611292478685041660278921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15482073534423498673526258113727737830366070641 : Int) * (124426980733374297663129 : Int) * (39608376243543415403649156249220271283159233464111611292478685041660278921 : Int) = (1926387665380396785657628828578111267536622261769477548708536435095689 : Int) * 11619604849708607917441110556949723207693598541681 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP2 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (1926387665380396785657628828578111267536622261769477548708536435095689) (39608376243543415403649156249220271283159233464111611292478685041660278921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39608376243543415403649156249220271283159233464111611292478685041660278921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39608376243543415403649156249220271283159233464111611292478685041660278921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1926387665380396785657628828578111267536622261769477548708536435095689 : Int) * 39608376243543415403649156249220271283159233464111611292478685041660278921 = (1926387665380396785657628828578111267536622261769477548708536435095689 : Int) * 39608376243543415403649156249220271283159233464111611292478685041660278921 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP2 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 2 q11EdgeS002G039082P04LogP2 q11EdgeS002G039082P04LogP3 q11EdgeS002G039082P04LogP2_exact hBridge19
theorem q11EdgeS002G039082P04LogP4_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P04LogP4 := by
  have hBridge1 : q11EdgeS002G039082P04LogP4 = N3.frac (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881) (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP3 = N3.frac (1926387665380396785657628828578111267536622261769477548708536435095689) (39608376243543415403649156249220271283159233464111611292478685041660278921) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (39608376243543415403649156249220271283159233464111611292478685041660278921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1926387665380396785657628828578111267536622261769477548708536435095689 : Int) * (124426980733374297663129 : Int) * (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 : Int) = (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881 : Int) * 39608376243543415403649156249220271283159233464111611292478685041660278921 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP3 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881) (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881 : Int) * 135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 = (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881 : Int) * 135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP3 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 3 q11EdgeS002G039082P04LogP3 q11EdgeS002G039082P04LogP4 q11EdgeS002G039082P04LogP3_exact hBridge19
theorem q11EdgeS002G039082P04LogP5_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P04LogP5 := by
  have hBridge1 : q11EdgeS002G039082P04LogP5 = N3.frac (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649) (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP4 = N3.frac (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881) (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239694600925296524366349325519672444045317555316369167273639446005260636673950105774202150881 : Int) * (124426980733374297663129 : Int) * (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 : Int) = (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649 : Int) * 135015216863371800788579164979616416621697028437664885897333249808909208281504683918956009894305761 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP4 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649) (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649 : Int) * 460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 = (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649 : Int) * 460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP4 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 4 q11EdgeS002G039082P04LogP4 q11EdgeS002G039082P04LogP5 q11EdgeS002G039082P04LogP4_exact hBridge19
theorem q11EdgeS002G039082P04LogP6_exact : (q11EdgeS002G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P04LogP6 := by
  have hBridge1 : q11EdgeS002G039082P04LogP6 = N3.frac (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721) (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241) := rfl
  have hBridge2 : q11EdgeS002G039082P04LogP5 = N3.frac (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649) (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201) := rfl
  have hBridge3 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hInt4 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge8 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge10 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge9.trans hBridge8
  have hInt11 : (460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29824475491225711738634589290155538767724646753540226468202025656476950004795586244717593315818172210182203768566649 : Int) * (124426980733374297663129 : Int) * (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 : Int) = (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721 : Int) * 460233680688560283569424285441107680995855611770634110079629126015261901891235433601572365534548266286038697837629304206201 * 3408754149202991130470041 := rfl
  have hBridge15 : (q11EdgeS002G039082P04LogP5 * (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721) (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721 : Int) * 1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 = (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721 : Int) * 1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 := rfl
  have hBridge19 : (q11EdgeS002G039082P04LogP5 * (q11EdgeS002G039082P04LogY ^ 2)) = q11EdgeS002G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04LogY ^ 2) 5 q11EdgeS002G039082P04LogP5 q11EdgeS002G039082P04LogP6 q11EdgeS002G039082P04LogP5_exact hBridge19
def q11EdgeS002G039082P04LogPositive : QI := ⟨((1098884463939 : Rat) / 1099511627776), ((1098884466005 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P04LogPositive_exact : logPos q11EdgeS002G039082P04LogArgument q11EdgeS002G039082P04LogK = q11EdgeS002G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P04LogArgument q11EdgeS002G039082P04LogK q11EdgeS002G039082P04LogDown q11EdgeS002G039082P04LogUp q11EdgeS002G039082P04LogY q11EdgeS002G039082P04LogH0 q11EdgeS002G039082P04LogP6 q11EdgeS002G039082P04LogPositive
    q11EdgeS002G039082P04LogDown_exact q11EdgeS002G039082P04LogUp_exact q11EdgeS002G039082P04LogY_exact q11EdgeS002G039082P04LogH0_exact q11EdgeS002G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04LogDown = N3.frac (746769539653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P04LogUp = N3.frac (373384769827) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P04LogY = N3.frac (-352742088123) (1846281167429) := rfl
  have hBridge7 : q11EdgeS002G039082P04LogH0 = N3.frac (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812) (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385) := rfl
  have hBridge8 : q11EdgeS002G039082P04LogP6 = N3.frac (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721) (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (746769539653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746769539652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1846281167429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846281167428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-352742088123 : Int) * 1 < (0 : Int) * 1846281167429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352742088122 rfl
  have hBridge16 : q11EdgeS002G039082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082P04LogY) = N3.frac (352742088123) (1846281167429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-352742088123) (1846281167429))
  have hInt18 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-352742088123 : Int) * (179394392523603980368898153547099701343533387028033745588705629019685071992284815146471605141082100229970751756950662547632812 : Int) * (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) = (-63279952616333167600839434526923027882387635503235344557868963505167897766410129440511452093192842046898261481962847686140329055550291876 : Int) * 1846281167429 * 177189967065095709174228349894826457183404410531694132380657213515875832228125641936605360730801082520124898667487282119387385 := rfl
  have hBridge22 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0) = N3.frac (-63279952616333167600839434526923027882387635503235344557868963505167897766410129440511452093192842046898261481962847686140329055550291876) (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63279952616333167600839434526923027882387635503235344557868963505167897766410129440511452093192842046898261481962847686140329055550291876 : Int) * (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) = (-126559905232666335201678869053846055764775271006470689115737927010335795532820258881022904186385684093796522963925695372280658111100583752 : Int) * 1 * 327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) = N3.frac (-126559905232666335201678869053846055764775271006470689115737927010335795532820258881022904186385684093796522963925695372280658111100583752) (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2896489225189309468916259305898769770981827268630297734217847637307382324271553888358171414752632820167086834928070474273891696797206373834590760509620829746389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352742088123 : Int) * (3710969437329735576537711891581202079221463092937676057907817206684774586134788091784764159808168669626280827059865714039251510866586384721 : Int) * (2896489225189309468916259305898769770981827268630297734217847637307382324271553888358171414752632820167086834928070474273891696797206373834590760509620829746389 : Int) = (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 1846281167429 * 1568823468650094398577250292078145536150780025598134210527993790119656779400069095757364551329317344245438914909744719168015654830176609775516924241 := rfl
  have hBridge32 : ((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) = N3.frac (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683) (2896489225189309468916259305898769770981827268630297734217847637307382324271553888358171414752632820167086834928070474273891696797206373834590760509620829746389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1846281167429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-352742088123 : Int) * (-352742088123 : Int) * (3408754149202991130470041 : Int) = (124426980733374297663129 : Int) * 1846281167429 * 1846281167429 := rfl
  have hBridge37 : (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) = N3.frac (124426980733374297663129) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082P04LogY ^ 2) = (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogY) := pow_two q11EdgeS002G039082P04LogY
  have hBridge39 : (q11EdgeS002G039082P04LogY ^ 2) = N3.frac (124426980733374297663129) (3408754149202991130470041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3408754149202991130470041 - (124426980733374297663129 : Int) * 1) * (3408754149202991130470041 : Int) = (3284327168469616832806912 : Int) * 1 * 3408754149202991130470041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2)) = N3.frac (3284327168469616832806912) (3408754149202991130470041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2896489225189309468916259305898769770981827268630297734217847637307382324271553888358171414752632820167086834928070474273891696797206373834590760509620829746389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3408754149202991130470041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2790761034406960802753998209051168798785976653245001125184520203577172017593165169066502141811331591848482620734523462407251589046520156809876809955394451406848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3284327168469616832806912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 3408754149202991130470041 * (2790761034406960802753998209051168798785976653245001125184520203577172017593165169066502141811331591848482620734523462407251589046520156809876809955394451406848 : Int) = (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 2896489225189309468916259305898769770981827268630297734217847637307382324271553888358171414752632820167086834928070474273891696797206373834590760509620829746389 * (3284327168469616832806912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))) = N3.frac (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683) (2790761034406960802753998209051168798785976653245001125184520203577172017593165169066502141811331591848482620734523462407251589046520156809876809955394451406848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2790761034406960802753998209051168798785976653245001125184520203577172017593165169066502141811331591848482620734523462407251589046520156809876809955394451406848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * (1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 : Int) = (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 1 * 2790761034406960802753998209051168798785976653245001125184520203577172017593165169066502141811331591848482620734523462407251589046520156809876809955394451406848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2)))) = N3.frac (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683) (1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G039082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((373384769827 : Int) * 1099511627776 - (746769539653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746769539653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746769539653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (746769539653 : Int) = (1 : Int) * 1099511627776 * (746769539653 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) / q11EdgeS002G039082P04LogDown) = N3.frac (1) (746769539653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-126559905232666335201678869053846055764775271006470689115737927010335795532820258881022904186385684093796522963925695372280658111100583752 : Int) * 1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 - (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165) * (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) = (-207832068101263850508253426504043617665055522016538400486258603806563342326392968580639927533741002225600317135817773783016550177400252059219420501301734616189867 : Int) * 327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 * 1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) = N3.frac (-207832068101263850508253426504043617665055522016538400486258603806563342326392968580639927533741002225600317135817773783016550177400252059219420501301734616189867) (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-207832068101263850508253426504043617665055522016538400486258603806563342326392968580639927533741002225600317135817773783016550177400252059219420501301734616189867 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) * (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Int) = (51204210930423411362048046990803883696183676141045085067239003858065598742583305717317365753480671084416693845869194215898505807253695555443808241653696250552718519279861699141 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogK : Rat) * L2.lo)) = N3.frac (51204210930423411362048046990803883696183676141045085067239003858065598742583305717317365753480671084416693845869194215898505807253695555443808241653696250552718519279861699141) (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-126559905232666335201678869053846055764775271006470689115737927010335795532820258881022904186385684093796522963925695372280658111100583752 : Int) * 1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 + (1309015108284325312547353779292921405639008161562013866965346508130976461744748275028272291607825087636561224975496474698179974727062306615446962768683 : Int) * 327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165) * (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) = (-207832067093322217129322935842581207609506039674502116083507926243246531065541093037183755761971337687574999655665630551884264659801671519381444407407573284303957 : Int) * 327142499249650966771812983404048480735931978241083825336909071188361349151550752443205785819323095233633163298698745717392818532095483165 * 1395380517203480401376999104525584399392988326622500562592260101788586008796582584533251070905665795924241310367261731203625794523260078404938404977697225703424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) = N3.frac (-207832067093322217129322935842581207609506039674502116083507926243246531065541093037183755761971337687574999655665630551884264659801671519381444407407573284303957) (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746769539653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-207832067093322217129322935842581207609506039674502116083507926243246531065541093037183755761971337687574999655665630551884264659801671519381444407407573284303957 : Int) * 746769539653 + (1 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) * (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) = (-207832067092602823165593550656430951246831567237377347387891394462937231536591462137760345673304324082459109347116025219082248100588911345823370640217560575521877 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 * 746769539653 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) / q11EdgeS002G039082P04LogDown)) = N3.frac (-207832067092602823165593550656430951246831567237377347387891394462937231536591462137760345673304324082459109347116025219082248100588911345823370640217560575521877) (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-207832067092602823165593550656430951246831567237377347387891394462937231536591462137760345673304324082459109347116025219082248100588911345823370640217560575521877 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240) * (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Int) = (51204211026616822935814213567748172553384703447568003109030901665675675286677157447783902569811585270248890187698409382638538755346550269496279566847777013515040045982058474939 : Int) * 537221499123339954530144655242349993766300505749662716598020139188605613386684295045301662298681331430832904491395766513395930891455130185901285916413431895818240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) / q11EdgeS002G039082P04LogDown)) + ((q11EdgeS002G039082P04LogK : Rat) * L2.hi)) = N3.frac (51204211026616822935814213567748172553384703447568003109030901665675675286677157447783902569811585270248890187698409382638538755346550269496279566847777013515040045982058474939) (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098884463939 : Int) * 51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 ≤ (51204210930423411362048046990803883696183676141045085067239003858065598742583305717317365753480671084416693845869194215898505807253695555443808241653696250552718519279861699141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42324932312824280120479908056533142544853256605824440116724209926424113577627737899187700047446768460259184502246065248783157720733260267082071956894645299341176118678090940416 rfl
  have hInt115 : (51204210930423411362048046990803883696183676141045085067239003858065598742583305717317365753480671084416693845869194215898505807253695555443808241653696250552718519279861699141 : Int) * 1099511627776 < ((1098884463939 : Int)+1) * 51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8908502280694926358606458143184378528135301758057883777587708254862279910940024003173374619404402216051631737244040047675652216882623577856328875893195724658823881321909059583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogK : Rat) * L2.lo))) = N3.frac (1098884463939) 1099511627776 := root129_rdn_cert (1098884463939 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098884466005 : Int)-1) * 51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 < (51204211026616822935814213567748172553384703447568003109030901665675675286677157447783902569811585270248890187698409382638538755346550269496279566847777013515040045982058474939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11057037494018612618714699087692479877918753968873552656214106866609114764055716345004709334307278872296535330059510242787437986440888708991931054713084319559002271395992305663 rfl
  have hInt119 : (51204211026616822935814213567748172553384703447568003109030901665675675286677157447783902569811585270248890187698409382638538755346550269496279566847777013515040045982058474939 : Int) * 1099511627776 ≤ (1098884466005 : Int) * 51233434593519206479086366199717521072988558363882323894311918181286393488567761902361074666851170676310816239490105296458809937615883844938400832787841024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40176397099500593860371667112025041195069804395008771238097811314677278724512045557356365332543891804014280909430595053671371951174995135946469778074756704440997728604007694336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) / q11EdgeS002G039082P04LogDown)) + ((q11EdgeS002G039082P04LogK : Rat) * L2.hi))) = N3.frac (1098884466005) 1099511627776 := root129_rup_cert (1098884466005 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082P04LogPositive.lo = N3.frac (1098884463939) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082P04LogPositive.hi = N3.frac (1098884466005) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098884463939 : Int) * 1099511627776 = (1098884463939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogK : Rat) * L2.lo))) = q11EdgeS002G039082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098884466005 : Int) * 1099511627776 = (1098884466005 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082P04LogY * q11EdgeS002G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P04LogY) * q11EdgeS002G039082P04LogP6) / ((1 : Rat) - (q11EdgeS002G039082P04LogY ^ 2))))) + ((q11EdgeS002G039082P04LogUp - q11EdgeS002G039082P04LogDown) / q11EdgeS002G039082P04LogDown)) + ((q11EdgeS002G039082P04LogK : Rat) * L2.hi))) = q11EdgeS002G039082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082P04LogValue : QI := ⟨((1098884463939 : Rat) / 1099511627776), ((1098884466005 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P04LogValue_exact : logI q11EdgeS002G039082P04LogArgument = q11EdgeS002G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P04LogArgument q11EdgeS002G039082P04LogK q11EdgeS002G039082P04LogPositive q11EdgeS002G039082P04LogValue q11EdgeS002G039082P04LogK_exact q11EdgeS002G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04LogArgument = N3.frac (4316917842484940626745320688297609756329961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (4316917842484940626745320688297609756329961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4316917842484940626745320688297609756329960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P04LogPositive.lo = N3.frac (1098884463939) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P04LogPositive.hi = N3.frac (1098884466005) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082P04LogValue.lo = N3.frac (1098884463939) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P04LogValue.hi = N3.frac (1098884466005) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1098884463939 : Int) * 1099511627776 = (1098884463939 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P04LogPositive.lo = q11EdgeS002G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1098884466005 : Int) * 1099511627776 = (1098884466005 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082P04LogPositive.hi = q11EdgeS002G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P04AtanMagnitude : Rat := ((2060993914548090904531 : Rat) / 263100601825000000000)
def q11EdgeS002G039082P04AtanReduced : Rat := ((263100601825000000000 : Rat) / 2060993914548090904531)
def q11EdgeS002G039082P04AtanRatio : Rat := ((-1008591507248090904531 : Rat) / 8507076260017363618124)
def q11EdgeS002G039082P04AtanDown : Rat := ((-130357135167 : Rat) / 1099511627776)
def q11EdgeS002G039082P04AtanUp : Rat := ((-65178567583 : Rat) / 549755813888)
def q11EdgeS002G039082P04AtanIndex : Nat := 1
theorem q11EdgeS002G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P04AtanArgument = q11EdgeS002G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P04AtanArgument = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (2060993914548090904531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060993914548090904531 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P04AtanMagnitude = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2060993914548090904531 : Int) * 263100601825000000000 = (2060993914548090904531 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082P04AtanArgument = q11EdgeS002G039082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P04AtanMagnitude = q11EdgeS002G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P04AtanMagnitude = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (2060993914548090904531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1797893312723090904530 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (2060993914548090904531 : Int) = (263100601825000000000 : Int) * 1 * (2060993914548090904531 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P04AtanMagnitude) = N3.frac (263100601825000000000) (2060993914548090904531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P04AtanReduced = N3.frac (263100601825000000000) (2060993914548090904531) := rfl
  have hInt14 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 2060993914548090904531 = (263100601825000000000 : Int) * 2060993914548090904531 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P04AtanMagnitude) = q11EdgeS002G039082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P04AtanIndex_exact : atIdx q11EdgeS002G039082P04AtanReduced = q11EdgeS002G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P04AtanReduced = N3.frac (263100601825000000000) (2060993914548090904531) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2060993914548090904531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060993914548090904530 rfl
  have hInt12 : (1 : Int) * 2060993914548090904531 ≤ (263100601825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43810900051909095469 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2060993914548090904531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060993914548090904530 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263100601825000000000 : Int) * 8 < (3 : Int) * 2060993914548090904531 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4078176929044272713592 rfl
  have hBridge25 : q11EdgeS002G039082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G039082P04AtanIndex]
theorem q11EdgeS002G039082P04AtanRatio_exact : (q11EdgeS002G039082P04AtanReduced - (q11EdgeS002G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P04AtanReduced * ((q11EdgeS002G039082P04AtanIndex : Rat) / 4)) = q11EdgeS002G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P04AtanReduced = N3.frac (263100601825000000000) (2060993914548090904531) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G039082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G039082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8243975658192363618124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 4 - (1 : Int) * 2060993914548090904531) * (8243975658192363618124 : Int) = (-1008591507248090904531 : Int) * 2060993914548090904531 * 4 := rfl
  have hBridge16 : (q11EdgeS002G039082P04AtanReduced - ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1008591507248090904531) (8243975658192363618124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (1 : Int) * (2060993914548090904531 : Int) = (65775150456250000000 : Int) * 2060993914548090904531 * 4 := rfl
  have hBridge22 : (q11EdgeS002G039082P04AtanReduced * ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65775150456250000000) (2060993914548090904531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2060993914548090904531 + (65775150456250000000 : Int) * 1) * (2060993914548090904531 : Int) = (2126769065004340904531 : Int) * 1 * 2060993914548090904531 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P04AtanReduced * ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2126769065004340904531) (2060993914548090904531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8243975658192363618124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2060993914548090904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8507076260017363618124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2126769065004340904531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1008591507248090904531 : Int) * 2060993914548090904531 * (8507076260017363618124 : Int) = (-1008591507248090904531 : Int) * 8243975658192363618124 * (2126769065004340904531 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P04AtanReduced - ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P04AtanReduced * ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1008591507248090904531) (8507076260017363618124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P04AtanRatio = N3.frac (-1008591507248090904531) (8507076260017363618124) := rfl
  have hInt35 : (8507076260017363618124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8507076260017363618124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1008591507248090904531 : Int) * 8507076260017363618124 = (-1008591507248090904531 : Int) * 8507076260017363618124 := rfl
  have hBridge38 : ((q11EdgeS002G039082P04AtanReduced - ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P04AtanReduced * ((q11EdgeS002G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P04AtanDown_exact : rdn q11EdgeS002G039082P04AtanRatio = q11EdgeS002G039082P04AtanDown := by
  have hBridge1 : q11EdgeS002G039082P04AtanRatio = N3.frac (-1008591507248090904531) (8507076260017363618124) := rfl
  have hInt2 : 0 < (8507076260017363618124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130357135167 : Int) * 8507076260017363618124 ≤ (-1008591507248090904531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7662574225478415113652 rfl
  have hInt4 : (-1008591507248090904531 : Int) * 1099511627776 < ((-130357135167 : Int)+1) * 8507076260017363618124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844502034538948504471 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P04AtanRatio) = N3.frac (-130357135167) 1099511627776 := root129_rdn_cert (-130357135167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130357135167 : Int) * 1099511627776 = (-130357135167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P04AtanRatio) = q11EdgeS002G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P04AtanUp_exact : rup q11EdgeS002G039082P04AtanRatio = q11EdgeS002G039082P04AtanUp := by
  have hBridge1 : q11EdgeS002G039082P04AtanRatio = N3.frac (-1008591507248090904531) (8507076260017363618124) := rfl
  have hInt2 : 0 < (8507076260017363618124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130357135166 : Int)-1) * 8507076260017363618124 < (-1008591507248090904531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7662574225478415113651 rfl
  have hInt4 : (-1008591507248090904531 : Int) * 1099511627776 ≤ (-130357135166 : Int) * 8507076260017363618124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 844502034538948504472 rfl
  have hBridge5 : (rup q11EdgeS002G039082P04AtanRatio) = N3.frac (-130357135166) 1099511627776 := root129_rup_cert (-130357135166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P04AtanUp = N3.frac (-65178567583) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130357135166 : Int) * 549755813888 = (-65178567583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P04AtanRatio) = q11EdgeS002G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P04AtanH0 : Rat := ((141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G039082P04AtanH1 : Rat := ((116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G039082P04AtanH2 : Rat := ((19242292232811306430149627812983157192335594618953892696599344144074320251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G039082P04AtanH3 : Rat := ((15902780376929061688052276795611591247951275414791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G039082P04AtanH4 : Rat := ((13145247171560393348706935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P04AtanP1 : Rat := ((16992982688947508117889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P04AtanP2 : Rat := ((288761460666869683432952251844729555121816321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P04AtanP3 : Rat := ((4906918502347313293843542220894895226695170502906535310433872266369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P04AtanP4 : Rat := ((83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P04AtanP5 : Rat := ((1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P04AtanP6 : Rat := ((24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P04AtanH6_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 6 0 = q11EdgeS002G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P04AtanH5_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 5 1 = q11EdgeS002G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16992982688947508117889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH6)) = q11EdgeS002G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 5 0 q11EdgeS002G039082P04AtanH6 q11EdgeS002G039082P04AtanH5 q11EdgeS002G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66968a1ce2559434 : q11EdgeS002G039082P04AtanH4 = N3.frac (13145247171560393348706935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanH4_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 4 2 = q11EdgeS002G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH4 = N3.frac (13145247171560393348706935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66968a1ce2559434
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16992982688947508117889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16992982688947508117889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH5) = N3.frac (-16992982688947508117889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16992982688947508117889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145247171560393348706935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH5)) = N3.frac (13145247171560393348706935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145247171560393348706935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145247171560393348706935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH5)) = q11EdgeS002G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 4 1 q11EdgeS002G039082P04AtanH5 q11EdgeS002G039082P04AtanH4 q11EdgeS002G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae2382877df31028 : q11EdgeS002G039082P04AtanH3 = N3.frac (15902780376929061688052276795611591247951275414791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanH3_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 3 3 = q11EdgeS002G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH3 = N3.frac (15902780376929061688052276795611591247951275414791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae2382877df31028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH4 = N3.frac (13145247171560393348706935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66968a1ce2559434
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16992982688947508117889 : Int) * (13145247171560393348706935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-24819661958695773169750909181074566894854651135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH4) = N3.frac (-24819661958695773169750909181074566894854651135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-24819661958695773169750909181074566894854651135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15902780376929061688052276795611591247951275414791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH4)) = N3.frac (15902780376929061688052276795611591247951275414791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15902780376929061688052276795611591247951275414791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15902780376929061688052276795611591247951275414791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH4)) = q11EdgeS002G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 3 2 q11EdgeS002G039082P04AtanH4 q11EdgeS002G039082P04AtanH3 q11EdgeS002G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5e930380a19cb75 : q11EdgeS002G039082P04AtanH2 = N3.frac (19242292232811306430149627812983157192335594618953892696599344144074320251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanH2_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 2 4 = q11EdgeS002G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH2 = N3.frac (19242292232811306430149627812983157192335594618953892696599344144074320251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5e930380a19cb75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH3 = N3.frac (15902780376929061688052276795611591247951275414791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae2382877df31028
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16992982688947508117889 : Int) * (15902780376929061688052276795611591247951275414791 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-38605095950184239053328939037789296353345649335583168547664814028899457 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH3) = N3.frac (-38605095950184239053328939037789296353345649335583168547664814028899457) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-38605095950184239053328939037789296353345649335583168547664814028899457 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19242292232811306430149627812983157192335594618953892696599344144074320251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH3)) = N3.frac (19242292232811306430149627812983157192335594618953892696599344144074320251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19242292232811306430149627812983157192335594618953892696599344144074320251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19242292232811306430149627812983157192335594618953892696599344144074320251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH3)) = q11EdgeS002G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 2 3 q11EdgeS002G039082P04AtanH3 q11EdgeS002G039082P04AtanH2 q11EdgeS002G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62b5bc1f79e726e7 : q11EdgeS002G039082P04AtanH1 = N3.frac (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanH1_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 1 5 = q11EdgeS002G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH1 = N3.frac (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62b5bc1f79e726e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH2 = N3.frac (19242292232811306430149627812983157192335594618953892696599344144074320251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5e930380a19cb75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16992982688947508117889 : Int) * (19242292232811306430149627812983157192335594618953892696599344144074320251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-326983938807831623835576871042576409098674964195836388096988970507434009291274467521162048070139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH2) = N3.frac (-326983938807831623835576871042576409098674964195836388096988970507434009291274467521162048070139) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-326983938807831623835576871042576409098674964195836388096988970507434009291274467521162048070139 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH2)) = N3.frac (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH2)) = q11EdgeS002G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 1 4 q11EdgeS002G039082P04AtanH2 q11EdgeS002G039082P04AtanH1 q11EdgeS002G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43886b25643e37bc : q11EdgeS002G039082P04AtanH0 = N3.frac (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanH0_exact : hsum (-q11EdgeS002G039082P04AtanDown ^ 2) 0 6 = q11EdgeS002G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge8 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (-16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P04AtanH0 = N3.frac (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43886b25643e37bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P04AtanH1 = N3.frac (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62b5bc1f79e726e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16992982688947508117889 : Int) * (116498335159226559660219463226197637075852723837028393182796321518699782890061406848699428637301263 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-659884730883980590019943057853341396614204216661316239537430656729544166618795945080489678251999494471711310575137531269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH1) = N3.frac (-659884730883980590019943057853341396614204216661316239537430656729544166618795945080489678251999494471711310575137531269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-659884730883980590019943057853341396614204216661316239537430656729544166618795945080489678251999494471711310575137531269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH1)) = N3.frac (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P04AtanDown ^ 2)) * q11EdgeS002G039082P04AtanH1)) = q11EdgeS002G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P04AtanDown ^ 2) 0 5 q11EdgeS002G039082P04AtanH1 q11EdgeS002G039082P04AtanH0 q11EdgeS002G039082P04AtanH1_exact hBridge33
theorem q11EdgeS002G039082P04AtanP0_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f48c4395838fd84f : q11EdgeS002G039082P04AtanP1 = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP1_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP1 = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f48c4395838fd84f
  have hBridge2 : q11EdgeS002G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP0 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16992982688947508117889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16992982688947508117889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP0 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 0 q11EdgeS002G039082P04AtanP0 q11EdgeS002G039082P04AtanP1 q11EdgeS002G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56354af468045699 : q11EdgeS002G039082P04AtanP2 = N3.frac (288761460666869683432952251844729555121816321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP2_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP2 = N3.frac (288761460666869683432952251844729555121816321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56354af468045699
  have hBridge2 : q11EdgeS002G039082P04AtanP1 = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f48c4395838fd84f
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16992982688947508117889 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (288761460666869683432952251844729555121816321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP1 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (288761460666869683432952251844729555121816321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288761460666869683432952251844729555121816321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (288761460666869683432952251844729555121816321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP1 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 1 q11EdgeS002G039082P04AtanP1 q11EdgeS002G039082P04AtanP2 q11EdgeS002G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2fd621e3c9b6cb4d : q11EdgeS002G039082P04AtanP3 = N3.frac (4906918502347313293843542220894895226695170502906535310433872266369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP3_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP3 = N3.frac (4906918502347313293843542220894895226695170502906535310433872266369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fd621e3c9b6cb4d
  have hBridge2 : q11EdgeS002G039082P04AtanP2 = N3.frac (288761460666869683432952251844729555121816321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56354af468045699
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288761460666869683432952251844729555121816321 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4906918502347313293843542220894895226695170502906535310433872266369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP2 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (4906918502347313293843542220894895226695170502906535310433872266369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4906918502347313293843542220894895226695170502906535310433872266369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4906918502347313293843542220894895226695170502906535310433872266369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP2 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 2 q11EdgeS002G039082P04AtanP2 q11EdgeS002G039082P04AtanP3 q11EdgeS002G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cfba155b65f0fdc6 : q11EdgeS002G039082P04AtanP4 = N3.frac (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP4_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP4 = N3.frac (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfba155b65f0fdc6
  have hBridge2 : q11EdgeS002G039082P04AtanP3 = N3.frac (4906918502347313293843542220894895226695170502906535310433872266369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fd621e3c9b6cb4d
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4906918502347313293843542220894895226695170502906535310433872266369 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP3 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP3 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 3 q11EdgeS002G039082P04AtanP3 q11EdgeS002G039082P04AtanP4 q11EdgeS002G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c94820cde662fd4 : q11EdgeS002G039082P04AtanP5 = N3.frac (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP5_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP5 = N3.frac (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c94820cde662fd4
  have hBridge2 : q11EdgeS002G039082P04AtanP4 = N3.frac (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfba155b65f0fdc6
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83383181166464127280389383387909550355361897074632799204998418067278860274973526061975041 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP4 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP4 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 4 q11EdgeS002G039082P04AtanP4 q11EdgeS002G039082P04AtanP5 q11EdgeS002G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bcfde2a5e74a0d3a : q11EdgeS002G039082P04AtanP6 = N3.frac (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanP6_exact : (q11EdgeS002G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P04AtanP6 = N3.frac (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bcfde2a5e74a0d3a
  have hBridge2 : q11EdgeS002G039082P04AtanP5 = N3.frac (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c94820cde662fd4
  have hBridge3 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357135167 : Int) * (-130357135167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16992982688947508117889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P04AtanDown ^ 2) = (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanDown) := pow_two q11EdgeS002G039082P04AtanDown
  have hBridge10 : (q11EdgeS002G039082P04AtanDown ^ 2) = N3.frac (16992982688947508117889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1416928954111098802099319250654218462531464385419450223064168139825171798505145813904315861489374069068003608449 : Int) * (16992982688947508117889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P04AtanP5 * (q11EdgeS002G039082P04AtanDown ^ 2)) = N3.frac (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P04AtanP5 * (q11EdgeS002G039082P04AtanDown ^ 2)) = q11EdgeS002G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P04AtanDown ^ 2) 5 q11EdgeS002G039082P04AtanP5 q11EdgeS002G039082P04AtanP6 q11EdgeS002G039082P04AtanP5_exact hBridge19
def q11EdgeS002G039082P04AtanSeries : QI := ⟨((-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241 : Rat) / (715 * 2 ^ 520)), ((-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G039082P04AtanShifted : QI := ⟨((29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423 : Rat) / (68187713623046875 * 2 ^ 520)), ((29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS002G039082P04AtanPositive : QI := ⟨((337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Rat) / (68187713623046875 * 2 ^ 520)), ((337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS002G039082P04AtanValue : QI := ⟨((793751697247 : Rat) / 549755813888), ((24804740539 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_50b77712149869bb : q11EdgeS002G039082P04AtanSeries.lo = N3.frac (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd769d87126046f0 : q11EdgeS002G039082P04AtanSeries.hi = N3.frac (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanSeries_exact : atser q11EdgeS002G039082P04AtanRatio = q11EdgeS002G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P04AtanRatio q11EdgeS002G039082P04AtanDown q11EdgeS002G039082P04AtanUp q11EdgeS002G039082P04AtanH0 q11EdgeS002G039082P04AtanP6 q11EdgeS002G039082P04AtanSeries
    q11EdgeS002G039082P04AtanDown_exact q11EdgeS002G039082P04AtanUp_exact q11EdgeS002G039082P04AtanH0_exact q11EdgeS002G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04AtanDown = N3.frac (-130357135167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P04AtanUp = N3.frac (-65178567583) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P04AtanH0 = N3.frac (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43886b25643e37bc
  have hBridge7 : q11EdgeS002G039082P04AtanP6 = N3.frac (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bcfde2a5e74a0d3a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-130357135167 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130357135166 rfl
  have hBridge11 : q11EdgeS002G039082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-130357135167 : Int) * (141363858563895991841055611402312311691519614388945976966148833953006075044307469759550004752155581234502963147925974604411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-18427787618542460314554015515535052431519656780531548830037132131051451850522934349353424958572237437599551491136206087217414081421637 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) = N3.frac (-18427787618542460314554015515535052431519656780531548830037132131051451850522934349353424958572237437599551491136206087217414081421637) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G039082P04AtanDown) = N3.frac (130357135167) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-130357135167) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (130357135167 : Int) * (24077849188678400059223506557935115473202675324092700345278964887838958891264953810899400976586724820282668053650693122304172488444161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) = N3.frac (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat)) = N3.frac (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-18427787618542460314554015515535052431519656780531548830037132131051451850522934349353424958572237437599551491136206087217414081421637 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) - (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat))) = N3.frac (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-18427787618542460314554015515535052431519656780531548830037132131051451850522934349353424958572237437599551491136206087217414081421637 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3138719441219191482613499449436458764156034313608767670547557596205870158717182039537424970944247489695421542617136211147442275564198241008909887 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289611767255427241560737415830457641289288815873501787303347824388309044395416329454895677737810910565274711342904535080726930306071662590589031414942481047671 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) + (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat))) = N3.frac (-289611767255427241560737415830457641289288815873501787303347824388309044395416329454895677737810910565274711342904535080726930306071662590589031414942481047671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65178567583 : Int) * 1099511627776 - (-130357135167 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G039082P04AtanUp - q11EdgeS002G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-289611767255427241560737415830457641289288815873501787303347824388309044395416329454895677737810910565274711342904535080726930306071662590589031414942481047671 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) + (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P04AtanUp - q11EdgeS002G039082P04AtanDown)) = N3.frac (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G039082P04AtanSeries.lo = N3.frac (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b77712149869bb
  have hBridge53 : q11EdgeS002G039082P04AtanSeries.hi = N3.frac (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd769d87126046f0
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) - (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat))) = q11EdgeS002G039082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G039082P04AtanDown * q11EdgeS002G039082P04AtanH0) + (((-q11EdgeS002G039082P04AtanDown) * q11EdgeS002G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P04AtanUp - q11EdgeS002G039082P04AtanDown)) = q11EdgeS002G039082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_161d733af99024c6 : q11EdgeS002G039082P04AtanShifted.lo = N3.frac (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e74e4fc056958183 : q11EdgeS002G039082P04AtanShifted.hi = N3.frac (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanShifted_exact : atanS q11EdgeS002G039082P04AtanReduced = q11EdgeS002G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P04AtanReduced q11EdgeS002G039082P04AtanRatio q11EdgeS002G039082P04AtanIndex q11EdgeS002G039082P04AtanSeries q11EdgeS002G039082P04AtanShifted
    q11EdgeS002G039082P04AtanIndex_exact q11EdgeS002G039082P04AtanRatio_exact q11EdgeS002G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082P04AtanSeries.lo = N3.frac (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b77712149869bb
  have hBridge9 : q11EdgeS002G039082P04AtanSeries.hi = N3.frac (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd769d87126046f0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-289611767255772500699271526893545126228726826337558951077844788832069275730998975172354567762160027312078578566771031450414815289297881240901093221453461135241 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G039082P04AtanSeries.lo) = N3.frac (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-289611767253195191347261481385019799269986701964891539631342370015444747169284188661639545319424891701584314583525258824975124570701417287978340290948483571831 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G039082P04AtanSeries.hi) = N3.frac (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082P04AtanShifted.lo = N3.frac (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161d733af99024c6
  have hBridge21 : q11EdgeS002G039082P04AtanShifted.hi = N3.frac (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e74e4fc056958183
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G039082P04AtanSeries.lo) = q11EdgeS002G039082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G039082P04AtanSeries.hi) = q11EdgeS002G039082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4cf359cbd76acc2d : q11EdgeS002G039082P04AtanPositive.lo = N3.frac (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_559de0c48769d98e : q11EdgeS002G039082P04AtanPositive.hi = N3.frac (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P04AtanPositive_exact : atanP q11EdgeS002G039082P04AtanMagnitude = q11EdgeS002G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P04AtanMagnitude q11EdgeS002G039082P04AtanReduced q11EdgeS002G039082P04AtanShifted q11EdgeS002G039082P04AtanPositive
    q11EdgeS002G039082P04AtanReduced_exact q11EdgeS002G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04AtanMagnitude = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (2060993914548090904531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1797893312723090904530 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P04AtanShifted.lo = N3.frac (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161d733af99024c6
  have hBridge24 : q11EdgeS002G039082P04AtanShifted.hi = N3.frac (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e74e4fc056958183
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (29717095717692055301289841249617087452116892754012733664801200631732823611324705440814855389144358161662536271745867549646139741738597806972591482972630634996420449769328441 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P04AtanShifted.hi) = N3.frac (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (29717095717446263927377184862715354730315880386381717162721230743405511911511642021088227484360683951327577801752399014008431308468966157343065807015449184749991919054516423 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P04AtanShifted.lo) = N3.frac (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P04AtanPositive.lo = N3.frac (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf359cbd76acc2d
  have hBridge46 : q11EdgeS002G039082P04AtanPositive.hi = N3.frac (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_559de0c48769d98e
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P04AtanShifted.hi) = q11EdgeS002G039082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P04AtanShifted.lo) = q11EdgeS002G039082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P04AtanValue_exact : atanI q11EdgeS002G039082P04AtanArgument = q11EdgeS002G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P04AtanArgument q11EdgeS002G039082P04AtanMagnitude q11EdgeS002G039082P04AtanPositive q11EdgeS002G039082P04AtanValue
    q11EdgeS002G039082P04AtanMagnitude_exact q11EdgeS002G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04AtanArgument = N3.frac (2060993914548090904531) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (2060993914548090904531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060993914548090904531 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P04AtanPositive.lo = N3.frac (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf359cbd76acc2d
  have hBridge10 : q11EdgeS002G039082P04AtanPositive.hi = N3.frac (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_559de0c48769d98e
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1587503394494 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183742611407015686377488464222949237078722477643214392872684226456944198446683666876477761826916802887432384632844129591709111965800723082382883209404149690046939637538095104 rfl
  have hInt13 : (337923745210252340412566803637135269007080453498874989476274709315451575661448336664083651717203060115903762553616879980674958916352387834410008072243479589503340180899655879 : Int) * 1099511627776 < ((1587503394494 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50304817057558457328454599100224102304767428648864739575371106361929367996250563797676049774385344348856013282276415485449921877230082520930106513236234309953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P04AtanPositive.lo) = N3.frac (1587503394494) 1099511627776 := root129_rdn_cert (1587503394494 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1587503394496 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219945657853135173921386556685903981592110070135334017898804479644477561303480740794531449292321881416733813569856830626512423120095364893408546435263191168465351245134036991 rfl
  have hInt17 : (337923745210498131787649697166359872447411181183121872675272128735239283023501676747904647454201405479609490081616859252494109339197622209425328917415815067766333660227669817 : Int) * 1099511627776 ≤ (1587503394496 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14101770611438969784556506637269357791379836156745114549250853174396005139453489879622362308980265819554584345263714450646610722935440709904443287377192831534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS002G039082P04AtanPositive.hi) = N3.frac (1587503394496) 1099511627776 := root129_rup_cert (1587503394496 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P04AtanValue.lo = N3.frac (793751697247) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G039082P04AtanValue.hi = N3.frac (24804740539) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587503394494 : Int) * 549755813888 = (793751697247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P04AtanPositive.lo) = q11EdgeS002G039082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587503394496 : Int) * 17179869184 = (24804740539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P04AtanPositive.hi) = q11EdgeS002G039082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P04 : EV := ⟨⟨((-568014688391 : Rat) / 1099511627776), ((-142003671675 : Rat) / 274877906944)⟩, ⟨((1098884463939 : Rat) / 2199023255552), ((1098884466005 : Rat) / 2199023255552)⟩, ⟨((793751697247 : Rat) / 549755813888), ((24804740539 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G039082P04AtU_exact : edge q11EdgeS002G039082P04U q11EdgeS002G039082Y = q11EdgeS002G039082P04 := by
  refine q11Edge082_exact q11EdgeS002G039082P04U q11EdgeS002G039082Y q11EdgeS002G039082P04LogArgument q11EdgeS002G039082P04AtanArgument q11EdgeS002G039082P04LogValue q11EdgeS002G039082P04AtanValue q11EdgeS002G039082P04
    q11EdgeS002G039082P04LogArgument_exact q11EdgeS002G039082P04AtanArgument_exact q11EdgeS002G039082P04LogValue_exact q11EdgeS002G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P04U = N3.frac (2060993914548090904531) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (2060993914548090904531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060993914548090904531 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P04LogValue.lo = N3.frac (1098884463939) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P04LogValue.hi = N3.frac (1098884466005) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1098884463939 : Int) * (2199023255552 : Int) = (1098884463939 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) = N3.frac (1098884463939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1098884466005 : Int) * (2199023255552 : Int) = (1098884466005 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) = N3.frac (1098884466005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P04AtanValue.lo = N3.frac (793751697247) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G039082P04AtanValue.hi = N3.frac (24804740539) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1098884463939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100138791613 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1100138791613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2060993914548090904531 : Int) * (-1100138791613 : Int) * (2772000690166519267109308989440000 : Int) = (-2267379354672683308686810486498503 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2267379354672683308686810486498503) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (793751697247 : Int) * (2165625539192593177429147648 : Int) = (652614216391565298986796875 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.lo) = N3.frac (652614216391565298986796875) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2267379354672683308686810486498503 : Int) * 2165625539192593177429147648 + (652614216391565298986796875 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (-1432033157691479725983710486498503 : Int) * 2772000690166519267109308989440000 * 2165625539192593177429147648 := rfl
  have hBridge57 : ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.lo)) = N3.frac (-1432033157691479725983710486498503) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1098884466005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100138789547 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1100138789547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2060993914548090904531 : Int) * (-1100138789547 : Int) * (2772000690166519267109308989440000 : Int) = (-2267379350414669881230454677737457 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2267379350414669881230454677737457) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67675798099768536794660864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (24804740539 : Int) * (67675798099768536794660864 : Int) = (20394194262262109011484375 : Int) * 252111994101734969 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.hi) = N3.frac (20394194262262109011484375) (67675798099768536794660864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67675798099768536794660864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2267379350414669881230454677737457 : Int) * 67675798099768536794660864 + (20394194262262109011484375 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (-1432033153432413896120054677737457 : Int) * 2772000690166519267109308989440000 * 67675798099768536794660864 := rfl
  have hBridge77 : ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.hi)) = N3.frac (-1432033153432413896120054677737457) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-568014688391 : Int) * 2772000690166519267109308989440000 ≤ (-1432033157691479725983710486498503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008211485739881101806805473820672 rfl
  have hInt80 : (-1432033157691479725983710486498503 : Int) * 1099511627776 < ((-568014688391 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763789204426638165302503515619327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.lo))) = N3.frac (-568014688391) 1099511627776 := root129_rdn_cert (-568014688391 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-568014686700 : Int)-1) * 2772000690166519267109308989440000 < (-1432033153432413896120054677737457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219448502850790120130062600634367 rfl
  have hInt84 : (-1432033153432413896120054677737457 : Int) * 1099511627776 ≤ (-568014686700 : Int) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2552552187315729146979246388805632 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.hi))) = N3.frac (-568014686700) 1099511627776 := root129_rup_cert (-568014686700 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P04.g.lo = N3.frac (-568014688391) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-568014688391 : Int) * 1099511627776 = (-568014688391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.lo))) = q11EdgeS002G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P04.g.hi = N3.frac (-142003671675) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-568014686700 : Int) * 274877906944 = (-142003671675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P04AtanValue.hi))) = q11EdgeS002G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P04.l.lo = N3.frac (1098884463939) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098884463939 : Int) * 2199023255552 = (1098884463939 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.lo) = q11EdgeS002G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P04.l.hi = N3.frac (1098884466005) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1098884466005 : Int) * 2199023255552 = (1098884466005 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P04LogValue.hi) = q11EdgeS002G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P04.a.lo = N3.frac (793751697247) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (793751697247 : Int) * 549755813888 = (793751697247 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G039082P04AtanValue.lo = q11EdgeS002G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P04.a.hi = N3.frac (24804740539) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (24804740539 : Int) * 17179869184 = (24804740539 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G039082P04AtanValue.hi = q11EdgeS002G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P04_exact : edge (q11EdgeS002G039082X - pinnedEdge 4) q11EdgeS002G039082Y = q11EdgeS002G039082P04 := by
  rw [q11EdgeS002G039082P04U_exact]
  exact q11EdgeS002G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
