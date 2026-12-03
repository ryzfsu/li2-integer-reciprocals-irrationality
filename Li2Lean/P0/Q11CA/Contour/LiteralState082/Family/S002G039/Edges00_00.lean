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
def q11EdgeS002G039082P00U : Rat := ((2691273899802428327031 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082P00LogArgument : Rat := ((7312177130438448219688049147759769485274961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082P00AtanArgument : Rat := ((2691273899802428327031 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082P00U_exact : q11EdgeS002G039082X - pinnedEdge 0 = q11EdgeS002G039082P00U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (8 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (2691273899802428327031 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 0) = N3.frac (2691273899802428327031) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P00U = N3.frac (2691273899802428327031) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2691273899802428327031 : Int) * 1260559970508674845000 = (2691273899802428327031 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 0) = q11EdgeS002G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P00LogArgument_exact : q11EdgeS002G039082P00U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P00LogArgument := by
  have hBridge1 : q11EdgeS002G039082P00U = N3.frac (2691273899802428327031) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2691273899802428327031 : Int) * (2691273899802428327031 : Int) * (1589011439248831194964659397935774025000000 : Int) = (7242955203757771026357424147759769485274961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082P00U * q11EdgeS002G039082P00U) = N3.frac (7242955203757771026357424147759769485274961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00U ^ 2) = (q11EdgeS002G039082P00U * q11EdgeS002G039082P00U) := pow_two q11EdgeS002G039082P00U
  have hBridge8 : (q11EdgeS002G039082P00U ^ 2) = N3.frac (7242955203757771026357424147759769485274961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7242955203757771026357424147759769485274961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P00U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P00LogArgument = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 = (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P00U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P00AtanArgument_exact : q11EdgeS002G039082P00U / q11EdgeS002G039082Y = q11EdgeS002G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P00U = N3.frac (2691273899802428327031) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2691273899802428327031 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (2691273899802428327031 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P00U / q11EdgeS002G039082Y) = N3.frac (2691273899802428327031) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P00AtanArgument = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2691273899802428327031 : Int) * 263100601825000000000 = (2691273899802428327031 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P00U / q11EdgeS002G039082Y) = q11EdgeS002G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P00LogK : Int := 2
def q11EdgeS002G039082P00LogDown : Rat := ((158113709503 : Rat) / 137438953472)
def q11EdgeS002G039082P00LogUp : Rat := ((1264909676025 : Rat) / 1099511627776)
def q11EdgeS002G039082P00LogY : Rat := ((20674756031 : Rat) / 295552662975)
theorem q11EdgeS002G039082P00LogK_exact : logRed q11EdgeS002G039082P00LogArgument = q11EdgeS002G039082P00LogK := by
  have hBridge1 : q11EdgeS002G039082P00LogArgument = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-356203988461145599074554635849519361249359 : Int) * 7312177130438448219688049147759769485274961 + (1639149092235501723404196754200325473624104 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P00LogArgument.num = (7312177130438448219688049147759769485274961 : Int) ∧ q11EdgeS002G039082P00LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-356203988461145599074554635849519361249359) (1639149092235501723404196754200325473624104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7312177130438448219688049147759769485274961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7312177130438448219688049147759769485274961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7312177130438448219688049147759769485274961 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7312177130438448219688049147759769485274961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P00LogArgument / pow2z (2 : Int)) = N3.frac (7312177130438448219688049147759769485274961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6356045756995324779858637591743096100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356045756995324779858637591743096099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7312177130438448219688049147759769485274961 : Int) * 3 ≤ (4 : Int) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3487651636665954460370402923693075944175117 rfl
  have hBridge42 : (q11EdgeS002G039082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6356045756995324779858637591743096100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356045756995324779858637591743096099999999 rfl
  have hInt45 : (2 : Int) * 6356045756995324779858637591743096100000000 ≤ (7312177130438448219688049147759769485274961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9224439877324695099346872259793116255824883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7312177130438448219688049147759769485274961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G039082P00LogDown_exact : rdn (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK) = q11EdgeS002G039082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogArgument = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7312177130438448219688049147759769485274961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK) = N3.frac (7312177130438448219688049147759769485274961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264909676024 : Int) * 6356045756995324779858637591743096100000000 ≤ (7312177130438448219688049147759769485274961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142779631047772697446425271508125644916736 rfl
  have hInt18 : (7312177130438448219688049147759769485274961 : Int) * 1099511627776 < ((1264909676024 : Int)+1) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6213266125947552082412212320234970455083263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK)) = N3.frac (1264909676024) 1099511627776 := root129_rdn_cert (1264909676024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P00LogDown = N3.frac (158113709503) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264909676024 : Int) * 137438953472 = (158113709503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK)) = q11EdgeS002G039082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P00LogUp_exact : rup (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK) = q11EdgeS002G039082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogArgument = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7312177130438448219688049147759769485274961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (7312177130438448219688049147759769485274961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK) = N3.frac (7312177130438448219688049147759769485274961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264909676025 : Int)-1) * 6356045756995324779858637591743096100000000 < (7312177130438448219688049147759769485274961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142779631047772697446425271508125644916735 rfl
  have hInt18 : (7312177130438448219688049147759769485274961 : Int) * 1099511627776 ≤ (1264909676025 : Int) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6213266125947552082412212320234970455083264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK)) = N3.frac (1264909676025) 1099511627776 := root129_rup_cert (1264909676025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P00LogUp = N3.frac (1264909676025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264909676025 : Int) * 1099511627776 = (1264909676025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P00LogArgument / pow2z q11EdgeS002G039082P00LogK)) = q11EdgeS002G039082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P00LogY_exact : logCoordinate q11EdgeS002G039082P00LogDown = q11EdgeS002G039082P00LogY := by
  have hBridge1 : q11EdgeS002G039082P00LogDown = N3.frac (158113709503) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((158113709503 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (20674756031 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P00LogDown - (1 : Rat)) = N3.frac (20674756031) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((158113709503 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (295552662975 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P00LogDown + (1 : Rat)) = N3.frac (295552662975) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20674756031 : Int) * 137438953472 * (295552662975 : Int) = (20674756031 : Int) * 137438953472 * (295552662975 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P00LogDown - (1 : Rat)) / (q11EdgeS002G039082P00LogDown + (1 : Rat))) = N3.frac (20674756031) (295552662975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P00LogDown = ((q11EdgeS002G039082P00LogDown - (1 : Rat)) / (q11EdgeS002G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P00LogDown = N3.frac (20674756031) (295552662975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt23 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20674756031 : Int) * 295552662975 = (20674756031 : Int) * 295552662975 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P00LogDown = q11EdgeS002G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P00LogH0 : Rat := ((392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732 : Rat) / 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125)
def q11EdgeS002G039082P00LogH1 : Rat := ((1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087 : Rat) / 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125)
def q11EdgeS002G039082P00LogH2 : Rat := ((10300329066002169318635904926227820413395002643599577573998575858823392 : Rat) / 51321576163284462110509867848033235867707846790182444374116171142578125)
def q11EdgeS002G039082P00LogH3 : Rat := ((84253618842244720071855157571087305784820782647 : Rat) / 587530250418646847979027708475392313458092578125)
def q11EdgeS002G039082P00LogH4 : Rat := ((107190239148913959134836 : Rat) / 960865142507753294356875)
def q11EdgeS002G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P00LogP1 : Rat := ((427445536941370872961 : Rat) / 87351376591613935850625)
def q11EdgeS002G039082P00LogP2 : Rat := ((182709687051096851621384224651355200907521 : Rat) / 7630262992449959064662697512667432642312890625)
def q11EdgeS002G039082P00LogP3 : Rat := ((78098440285945930726937209991424092793543381626256583200439681 : Rat) / 666513976146551455980647634390042024255946062210161615248261962890625)
def q11EdgeS002G039082P00LogP4 : Rat := ((33382829742309748535467996631191341434910557655113199185573662446685045741994365441 : Rat) / 58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625)
def q11EdgeS002G039082P00LogP5 : Rat := ((14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801 : Rat) / 5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625)
def q11EdgeS002G039082P00LogP6 : Rat := ((6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761 : Rat) / 444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625)
theorem q11EdgeS002G039082P00LogH6_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 6 0 = q11EdgeS002G039082P00LogH6 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P00LogH5_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 5 1 = q11EdgeS002G039082P00LogH5 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87351376591613935850625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH6)) = q11EdgeS002G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 5 0 q11EdgeS002G039082P00LogH6 q11EdgeS002G039082P00LogH5 q11EdgeS002G039082P00LogH6_exact hBridge32
theorem q11EdgeS002G039082P00LogH4_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 4 2 = q11EdgeS002G039082P00LogH4 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH4 = N3.frac (107190239148913959134836) (960865142507753294356875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (1 : Int) * (960865142507753294356875 : Int) = (427445536941370872961 : Int) * 87351376591613935850625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH5) = N3.frac (427445536941370872961) (960865142507753294356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 960865142507753294356875 + (427445536941370872961 : Int) * 9) * (960865142507753294356875 : Int) = (107190239148913959134836 : Int) * 9 * 960865142507753294356875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH5)) = N3.frac (107190239148913959134836) (960865142507753294356875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107190239148913959134836 : Int) * 960865142507753294356875 = (107190239148913959134836 : Int) * 960865142507753294356875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH5)) = q11EdgeS002G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 4 1 q11EdgeS002G039082P00LogH5 q11EdgeS002G039082P00LogH4 q11EdgeS002G039082P00LogH5_exact hBridge32
theorem q11EdgeS002G039082P00LogH3_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 3 3 = q11EdgeS002G039082P00LogH3 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH3 = N3.frac (84253618842244720071855157571087305784820782647) (587530250418646847979027708475392313458092578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH4 = N3.frac (107190239148913959134836) (960865142507753294356875) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (960865142507753294356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83932892916949549711289672639341759065441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (107190239148913959134836 : Int) * (83932892916949549711289672639341759065441796875 : Int) = (45817989327881480080783561677935245625569396 : Int) * 87351376591613935850625 * 960865142507753294356875 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH4) = N3.frac (45817989327881480080783561677935245625569396) (83932892916949549711289672639341759065441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83932892916949549711289672639341759065441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587530250418646847979027708475392313458092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83932892916949549711289672639341759065441796875 + (45817989327881480080783561677935245625569396 : Int) * 7) * (587530250418646847979027708475392313458092578125 : Int) = (84253618842244720071855157571087305784820782647 : Int) * 7 * 83932892916949549711289672639341759065441796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH4)) = N3.frac (84253618842244720071855157571087305784820782647) (587530250418646847979027708475392313458092578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587530250418646847979027708475392313458092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587530250418646847979027708475392313458092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84253618842244720071855157571087305784820782647 : Int) * 587530250418646847979027708475392313458092578125 = (84253618842244720071855157571087305784820782647 : Int) * 587530250418646847979027708475392313458092578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH4)) = q11EdgeS002G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 3 2 q11EdgeS002G039082P00LogH4 q11EdgeS002G039082P00LogH3 q11EdgeS002G039082P00LogH4_exact hBridge32
theorem q11EdgeS002G039082P00LogH2_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 2 4 = q11EdgeS002G039082P00LogH2 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH2 = N3.frac (10300329066002169318635904926227820413395002643599577573998575858823392) (51321576163284462110509867848033235867707846790182444374116171142578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH3 = N3.frac (84253618842244720071855157571087305784820782647) (587530250418646847979027708475392313458092578125) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587530250418646847979027708475392313458092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (84253618842244720071855157571087305784820782647 : Int) * (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) = (36013833345276896533931356621173239853433285563088699175341630307767 : Int) * 87351376591613935850625 * 587530250418646847979027708475392313458092578125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH3) = N3.frac (36013833345276896533931356621173239853433285563088699175341630307767) (51321576163284462110509867848033235867707846790182444374116171142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51321576163284462110509867848033235867707846790182444374116171142578125 + (36013833345276896533931356621173239853433285563088699175341630307767 : Int) * 5) * (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) = (10300329066002169318635904926227820413395002643599577573998575858823392 : Int) * 5 * 51321576163284462110509867848033235867707846790182444374116171142578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH3)) = N3.frac (10300329066002169318635904926227820413395002643599577573998575858823392) (51321576163284462110509867848033235867707846790182444374116171142578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10300329066002169318635904926227820413395002643599577573998575858823392 : Int) * 51321576163284462110509867848033235867707846790182444374116171142578125 = (10300329066002169318635904926227820413395002643599577573998575858823392 : Int) * 51321576163284462110509867848033235867707846790182444374116171142578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH3)) = q11EdgeS002G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 2 3 q11EdgeS002G039082P00LogH3 q11EdgeS002G039082P00LogH2 q11EdgeS002G039082P00LogH3_exact hBridge32
theorem q11EdgeS002G039082P00LogH1_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 1 5 = q11EdgeS002G039082P00LogH1 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH1 = N3.frac (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087) (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH2 = N3.frac (10300329066002169318635904926227820413395002643599577573998575858823392) (51321576163284462110509867848033235867707846790182444374116171142578125) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51321576163284462110509867848033235867707846790182444374116171142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (10300329066002169318635904926227820413395002643599577573998575858823392 : Int) * (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) = (4402829688290106406215103087840503540836652092036827941811638021377303054369468821367103712 : Int) * 87351376591613935850625 * 51321576163284462110509867848033235867707846790182444374116171142578125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH2) = N3.frac (4402829688290106406215103087840503540836652092036827941811638021377303054369468821367103712) (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 + (4402829688290106406215103087840503540836652092036827941811638021377303054369468821367103712 : Int) * 3) * (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) = (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087 : Int) * 3 * 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH2)) = N3.frac (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087) (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087 : Int) * 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 = (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087 : Int) * 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH2)) = q11EdgeS002G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 1 4 q11EdgeS002G039082P00LogH2 q11EdgeS002G039082P00LogH1 q11EdgeS002G039082P00LogH2_exact hBridge32
theorem q11EdgeS002G039082P00LogH0_exact : hsum (q11EdgeS002G039082P00LogY ^ 2) 0 6 = q11EdgeS002G039082P00LogH0 := by
  have hBridge1 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt2 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge6 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge8 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P00LogH0 = N3.frac (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732) (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P00LogH1 = N3.frac (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087) (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125) := rfl
  have hInt19 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (427445536941370872961 : Int) * (1498739605259709477336628401606125638018908453368926740277961235736081739313255686930497963087 : Int) * (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) = (640629555305534747288992237358980557906758888332114837615094856283552301874760425348025635223391515677641544390607 : Int) * 87351376591613935850625 * 4483010326714258112791239895554855403434215403830669737008448793144113308776658654327392578125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH1) = N3.frac (640629555305534747288992237358980557906758888332114837615094856283552301874760425348025635223391515677641544390607) (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 + (640629555305534747288992237358980557906758888332114837615094856283552301874760425348025635223391515677641544390607 : Int) * 1) * (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) = (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732 : Int) * 1 * 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH1)) = N3.frac (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732) (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732 : Int) * 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 = (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732 : Int) * 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P00LogY ^ 2) * q11EdgeS002G039082P00LogH1)) = q11EdgeS002G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 0 5 q11EdgeS002G039082P00LogH1 q11EdgeS002G039082P00LogH0 q11EdgeS002G039082P00LogH1_exact hBridge32
theorem q11EdgeS002G039082P00LogP0_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P00LogP0 := by
  have hBridge1 : q11EdgeS002G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P00LogP1_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P00LogP1 := by
  have hBridge1 : q11EdgeS002G039082P00LogP1 = N3.frac (427445536941370872961) (87351376591613935850625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (427445536941370872961 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 1 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP0 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427445536941370872961 : Int) * 87351376591613935850625 = (427445536941370872961 : Int) * 87351376591613935850625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP0 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 0 q11EdgeS002G039082P00LogP0 q11EdgeS002G039082P00LogP1 q11EdgeS002G039082P00LogP0_exact hBridge19
theorem q11EdgeS002G039082P00LogP2_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P00LogP2 := by
  have hBridge1 : q11EdgeS002G039082P00LogP2 = N3.frac (182709687051096851621384224651355200907521) (7630262992449959064662697512667432642312890625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP1 = N3.frac (427445536941370872961) (87351376591613935850625) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7630262992449959064662697512667432642312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427445536941370872961 : Int) * (427445536941370872961 : Int) * (7630262992449959064662697512667432642312890625 : Int) = (182709687051096851621384224651355200907521 : Int) * 87351376591613935850625 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP1 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (182709687051096851621384224651355200907521) (7630262992449959064662697512667432642312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7630262992449959064662697512667432642312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7630262992449959064662697512667432642312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182709687051096851621384224651355200907521 : Int) * 7630262992449959064662697512667432642312890625 = (182709687051096851621384224651355200907521 : Int) * 7630262992449959064662697512667432642312890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP1 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 1 q11EdgeS002G039082P00LogP1 q11EdgeS002G039082P00LogP2 q11EdgeS002G039082P00LogP1_exact hBridge19
theorem q11EdgeS002G039082P00LogP3_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P00LogP3 := by
  have hBridge1 : q11EdgeS002G039082P00LogP3 = N3.frac (78098440285945930726937209991424092793543381626256583200439681) (666513976146551455980647634390042024255946062210161615248261962890625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP2 = N3.frac (182709687051096851621384224651355200907521) (7630262992449959064662697512667432642312890625) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (7630262992449959064662697512667432642312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666513976146551455980647634390042024255946062210161615248261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182709687051096851621384224651355200907521 : Int) * (427445536941370872961 : Int) * (666513976146551455980647634390042024255946062210161615248261962890625 : Int) = (78098440285945930726937209991424092793543381626256583200439681 : Int) * 7630262992449959064662697512667432642312890625 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP2 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (78098440285945930726937209991424092793543381626256583200439681) (666513976146551455980647634390042024255946062210161615248261962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666513976146551455980647634390042024255946062210161615248261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666513976146551455980647634390042024255946062210161615248261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78098440285945930726937209991424092793543381626256583200439681 : Int) * 666513976146551455980647634390042024255946062210161615248261962890625 = (78098440285945930726937209991424092793543381626256583200439681 : Int) * 666513976146551455980647634390042024255946062210161615248261962890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP2 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 2 q11EdgeS002G039082P00LogP2 q11EdgeS002G039082P00LogP3 q11EdgeS002G039082P00LogP2_exact hBridge19
theorem q11EdgeS002G039082P00LogP4_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P00LogP4 := by
  have hBridge1 : q11EdgeS002G039082P00LogP4 = N3.frac (33382829742309748535467996631191341434910557655113199185573662446685045741994365441) (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP3 = N3.frac (78098440285945930726937209991424092793543381626256583200439681) (666513976146551455980647634390042024255946062210161615248261962890625) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (666513976146551455980647634390042024255946062210161615248261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78098440285945930726937209991424092793543381626256583200439681 : Int) * (427445536941370872961 : Int) * (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 : Int) = (33382829742309748535467996631191341434910557655113199185573662446685045741994365441 : Int) * 666513976146551455980647634390042024255946062210161615248261962890625 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP3 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (33382829742309748535467996631191341434910557655113199185573662446685045741994365441) (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33382829742309748535467996631191341434910557655113199185573662446685045741994365441 : Int) * 58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 = (33382829742309748535467996631191341434910557655113199185573662446685045741994365441 : Int) * 58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP3 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 3 q11EdgeS002G039082P00LogP3 q11EdgeS002G039082P00LogP4 q11EdgeS002G039082P00LogP3_exact hBridge19
theorem q11EdgeS002G039082P00LogP5_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P00LogP5 := by
  have hBridge1 : q11EdgeS002G039082P00LogP5 = N3.frac (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801) (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP4 = N3.frac (33382829742309748535467996631191341434910557655113199185573662446685045741994365441) (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33382829742309748535467996631191341434910557655113199185573662446685045741994365441 : Int) * (427445536941370872961 : Int) * (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 : Int) = (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801 : Int) * 58220913333951404062223894747465654590054745504294412168940893417456016997099463043212890625 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP4 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801) (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801 : Int) * 5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 = (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801 : Int) * 5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP4 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 4 q11EdgeS002G039082P00LogP4 q11EdgeS002G039082P00LogP5 q11EdgeS002G039082P00LogP4_exact hBridge19
theorem q11EdgeS002G039082P00LogP6_exact : (q11EdgeS002G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P00LogP6 := by
  have hBridge1 : q11EdgeS002G039082P00LogP6 = N3.frac (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761) (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625) := rfl
  have hBridge2 : q11EdgeS002G039082P00LogP5 = N3.frac (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801) (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625) := rfl
  have hBridge3 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hInt4 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge8 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge10 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge9.trans hBridge8
  have hInt11 : (5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14269341583823955917194895486159676517586752676955126587301531094603313655377143875673573148337419740801 : Int) * (427445536941370872961 : Int) * (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 : Int) = (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761 : Int) * 5085676926141706348284370486989973744185185594066003100952625979053566592498125473990214832571234016513824462890625 * 87351376591613935850625 := rfl
  have hBridge15 : (q11EdgeS002G039082P00LogP5 * (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761) (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761 : Int) * 444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 = (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761 : Int) * 444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P00LogP5 * (q11EdgeS002G039082P00LogY ^ 2)) = q11EdgeS002G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00LogY ^ 2) 5 q11EdgeS002G039082P00LogP5 q11EdgeS002G039082P00LogP6 q11EdgeS002G039082P00LogP5_exact hBridge19
def q11EdgeS002G039082P00LogPositive : QI := ⟨((1678326403609 : Rat) / 1099511627776), ((1678326403611 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P00LogPositive_exact : logPos q11EdgeS002G039082P00LogArgument q11EdgeS002G039082P00LogK = q11EdgeS002G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P00LogArgument q11EdgeS002G039082P00LogK q11EdgeS002G039082P00LogDown q11EdgeS002G039082P00LogUp q11EdgeS002G039082P00LogY q11EdgeS002G039082P00LogH0 q11EdgeS002G039082P00LogP6 q11EdgeS002G039082P00LogPositive
    q11EdgeS002G039082P00LogDown_exact q11EdgeS002G039082P00LogUp_exact q11EdgeS002G039082P00LogY_exact q11EdgeS002G039082P00LogH0_exact q11EdgeS002G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00LogDown = N3.frac (158113709503) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G039082P00LogUp = N3.frac (1264909676025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082P00LogY = N3.frac (20674756031) (295552662975) := rfl
  have hBridge7 : q11EdgeS002G039082P00LogH0 = N3.frac (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732) (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125) := rfl
  have hBridge8 : q11EdgeS002G039082P00LogP6 = N3.frac (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761) (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (158113709503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158113709502 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (295552662975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295552662974 rfl
  have hInt15 : (0 : Int) * 295552662975 ≤ (20674756031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20674756031 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20674756031 : Int) * (392237752868216923565185519735586958860166049631414353610967295243408179924230421922594567743208410787242125186968732 : Int) * (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) = (8109419846698055388695585345787196003019166920278529234378312715077410880883216038677836654616736150213459585566538794525422692 : Int) * 295552662975 * 391597123312911388817896527498227978302259290743082238773352200387124627622355661497246542107985019271564483642578125 := rfl
  have hBridge21 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0) = N3.frac (8109419846698055388695585345787196003019166920278529234378312715077410880883216038677836654616736150213459585566538794525422692) (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8109419846698055388695585345787196003019166920278529234378312715077410880883216038677836654616736150213459585566538794525422692 : Int) * (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) = (16218839693396110777391170691574392006038333840557058468756625430154821761766432077355673309233472300426919171133077589050845384 : Int) * 1 * 115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) = N3.frac (16218839693396110777391170691574392006038333840557058468756625430154821761766432077355673309233472300426919171133077589050845384) (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (131296575204190057018751446720635898985914883898799527261017536382966564203964817745472033800917391296964765687282462165004868301092088222503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20674756031 : Int) * (6099366375097462310008799455859643704825776101298532768611404895265683216657409797852081677356022296492150481516111719381761 : Int) * (131296575204190057018751446720635898985914883898799527261017536382966564203964817745472033800917391296964765687282462165004868301092088222503662109375 : Int) = (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 295552662975 * 444240880398685763249978196954650190073845278296970239846703030312855411361278118578495050695516039266249706127461638937056064605712890625 := rfl
  have hBridge31 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) = N3.frac (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591) (131296575204190057018751446720635898985914883898799527261017536382966564203964817745472033800917391296964765687282462165004868301092088222503662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (295552662975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20674756031 : Int) * (20674756031 : Int) * (87351376591613935850625 : Int) = (427445536941370872961 : Int) * 295552662975 * 295552662975 := rfl
  have hBridge36 : (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) = N3.frac (427445536941370872961) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082P00LogY ^ 2) = (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogY) := pow_two q11EdgeS002G039082P00LogY
  have hBridge38 : (q11EdgeS002G039082P00LogY ^ 2) = N3.frac (427445536941370872961) (87351376591613935850625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87351376591613935850625 - (427445536941370872961 : Int) * 1) * (87351376591613935850625 : Int) = (86923931054672564977664 : Int) * 1 * 87351376591613935850625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2)) = N3.frac (86923931054672564977664) (87351376591613935850625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131296575204190057018751446720635898985914883898799527261017536382966564203964817745472033800917391296964765687282462165004868301092088222503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87351376591613935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (130654088076035215343859479718038978581969968248286370459264684923277119978062529515295766633900715613514632373734225595147223040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86923931054672564977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 87351376591613935850625 * (130654088076035215343859479718038978581969968248286370459264684923277119978062529515295766633900715613514632373734225595147223040000000000000000000000 : Int) = (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 131296575204190057018751446720635898985914883898799527261017536382966564203964817745472033800917391296964765687282462165004868301092088222503662109375 * (86923931054672564977664 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))) = N3.frac (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591) (130654088076035215343859479718038978581969968248286370459264684923277119978062529515295766633900715613514632373734225595147223040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (130654088076035215343859479718038978581969968248286370459264684923277119978062529515295766633900715613514632373734225595147223040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * (65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 : Int) = (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 1 * 130654088076035215343859479718038978581969968248286370459264684923277119978062529515295766633900715613514632373734225595147223040000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2)))) = N3.frac (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591) (65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G039082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G039082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1264909676025 : Int) * 137438953472 - (158113709503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264909676024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (158113709503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1264909676024 : Int) = (1 : Int) * 1099511627776 * (158113709503 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) / q11EdgeS002G039082P00LogDown) = N3.frac (1) (1264909676024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16218839693396110777391170691574392006038333840557058468756625430154821761766432077355673309233472300426919171133077589050845384 : Int) * 65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 - (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875) * (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Int) = (234967550549255139338902016001087347966001601143726341554586425071119184837502794259893086784061116054165807603851922829917608487437241004142508385327 : Int) * 115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 * 65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) = N3.frac (234967550549255139338902016001087347966001601143726341554586425071119184837502794259893086784061116054165807603851922829917608487437241004142508385327) (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((234967550549255139338902016001087347966001601143726341554586425071119184837502794259893086784061116054165807603851922829917608487437241004142508385327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000) * (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Int) = (2559405378531642663684826580070130093899712190083510555189136717722655066105351696182863079930014933133370358438267720534529485540622487126704366822447 : Int) * 1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogK : Rat) * L2.lo)) = N3.frac (2559405378531642663684826580070130093899712190083510555189136717722655066105351696182863079930014933133370358438267720534529485540622487126704366822447) (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16218839693396110777391170691574392006038333840557058468756625430154821761766432077355673309233472300426919171133077589050845384 : Int) * 65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 + (126102911748824867106649618213103686975857898254577507289299770853777107430923262878980816504821018108571558311884784793957842826150591 : Int) * 115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875) * (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) = (140980530329556967573023073406559293587841924279794661356018096029896021335443972890844724506933342241647833049668897701946571143833998504044550469399 : Int) * 115737572608480415165334956040106593580883252838052722228889040291990509596992458398078891150125442457117577834994792938232421875 * 65327044038017607671929739859019489290984984124143185229632342461638559989031264757647883316950357806757316186867112797573611520000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) = N3.frac (140980530329556967573023073406559293587841924279794661356018096029896021335443972890844724506933342241647833049668897701946571143833998504044550469399) (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264909676024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((140980530329556967573023073406559293587841924279794661356018096029896021335443972890844724506933342241647833049668897701946571143833998504044550469399 : Int) * 1264909676024 + (1 : Int) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000) * (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) = (140980530330352310115858031479185879298366493053848832718791753031970982382591053737983055304978765260396205212310257508711430535833998504044550469399 : Int) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 * 1264909676024 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) / q11EdgeS002G039082P00LogDown)) = N3.frac (140980530330352310115858031479185879298366493053848832718791753031970982382591053737983055304978765260396205212310257508711430535833998504044550469399) (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((140980530330352310115858031479185879298366493053848832718791753031970982382591053737983055304978765260396205212310257508711430535833998504044550469399 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000) * (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Int) = (1535643227119784824725424842876982469174888282405377161169684266133916121248373071039583518840213218462454490519121807151926682106300653251746932766487 : Int) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) / q11EdgeS002G039082P00LogDown)) + ((q11EdgeS002G039082P00LogK : Rat) * L2.hi)) = N3.frac (1535643227119784824725424842876982469174888282405377161169684266133916121248373071039583518840213218462454490519121807151926682106300653251746932766487) (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1678326403609 : Int) * 1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 ≤ (2559405378531642663684826580070130093899712190083510555189136717722655066105351696182863079930014933133370358438267720534529485540622487126704366822447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499218322512831029855907448435856585720665967105890437675567700938038081842830147063708846174089741586872943638413870086525483872323523276109745487872 rfl
  have hInt114 : (2559405378531642663684826580070130093899712190083510555189136717722655066105351696182863079930014933133370358438267720534529485540622487126704366822447 : Int) * 1099511627776 < ((1678326403609 : Int)+1) * 1676727463642451930246196656381500225135281259186341754227230123182056373051802462112962338468392517040104448796255895137722695680000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177509141129620900390289207945643639414615292080451316551662422244018291208972315049253492294302775453231505157842025051197211807676476723890254512127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogK : Rat) * L2.lo))) = N3.frac (1678326403609) 1099511627776 := root129_rdn_cert (1678326403609 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1678326403611 : Int)-1) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 < (1535643227119784824725424842876982469174888282405377161169684266133916121248373071039583518840213218462454490519121807151926682106300653251746932766487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172253361273631533477896212876006136857884450154059177679327754259568650741741478085138209512747798811447363780414285652193479600417561695352271142911 rfl
  have hInt118 : (1535643227119784824725424842876982469174888282405377161169684266133916121248373071039583518840213218462454490519121807151926682106300653251746932766487 : Int) * 1099511627776 ≤ (1678326403611 : Int) * 1006036478185471158147717993828900135081168755511805052536338073909233823831081477267777403081035510224062669277753537082633617408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833783116911839624669821780952893998223284305357745874857010319649665173089339999182639193568287711412615305497339251430440137807582438304647728857088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) / q11EdgeS002G039082P00LogDown)) + ((q11EdgeS002G039082P00LogK : Rat) * L2.hi))) = N3.frac (1678326403611) 1099511627776 := root129_rup_cert (1678326403611 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082P00LogPositive.lo = N3.frac (1678326403609) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G039082P00LogPositive.hi = N3.frac (1678326403611) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1678326403609 : Int) * 1099511627776 = (1678326403609 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogK : Rat) * L2.lo))) = q11EdgeS002G039082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1678326403611 : Int) * 1099511627776 = (1678326403611 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P00LogY * q11EdgeS002G039082P00LogP6) / ((1 : Rat) - (q11EdgeS002G039082P00LogY ^ 2))))) + ((q11EdgeS002G039082P00LogUp - q11EdgeS002G039082P00LogDown) / q11EdgeS002G039082P00LogDown)) + ((q11EdgeS002G039082P00LogK : Rat) * L2.hi))) = q11EdgeS002G039082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082P00LogValue : QI := ⟨((1678326403609 : Rat) / 1099511627776), ((1678326403611 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P00LogValue_exact : logI q11EdgeS002G039082P00LogArgument = q11EdgeS002G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P00LogArgument q11EdgeS002G039082P00LogK q11EdgeS002G039082P00LogPositive q11EdgeS002G039082P00LogValue q11EdgeS002G039082P00LogK_exact q11EdgeS002G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00LogArgument = N3.frac (7312177130438448219688049147759769485274961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (7312177130438448219688049147759769485274961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7312177130438448219688049147759769485274960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P00LogPositive.lo = N3.frac (1678326403609) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P00LogPositive.hi = N3.frac (1678326403611) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082P00LogValue.lo = N3.frac (1678326403609) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P00LogValue.hi = N3.frac (1678326403611) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1678326403609 : Int) * 1099511627776 = (1678326403609 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P00LogPositive.lo = q11EdgeS002G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1678326403611 : Int) * 1099511627776 = (1678326403611 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082P00LogPositive.hi = q11EdgeS002G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P00AtanMagnitude : Rat := ((2691273899802428327031 : Rat) / 263100601825000000000)
def q11EdgeS002G039082P00AtanReduced : Rat := ((263100601825000000000 : Rat) / 2691273899802428327031)
def q11EdgeS002G039082P00AtanRatio : Rat := ((263100601825000000000 : Rat) / 2691273899802428327031)
def q11EdgeS002G039082P00AtanDown : Rat := ((107488937117 : Rat) / 1099511627776)
def q11EdgeS002G039082P00AtanUp : Rat := ((53744468559 : Rat) / 549755813888)
def q11EdgeS002G039082P00AtanIndex : Nat := 0
theorem q11EdgeS002G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P00AtanArgument = q11EdgeS002G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P00AtanArgument = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (2691273899802428327031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691273899802428327031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P00AtanMagnitude = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2691273899802428327031 : Int) * 263100601825000000000 = (2691273899802428327031 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082P00AtanArgument = q11EdgeS002G039082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P00AtanMagnitude = q11EdgeS002G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P00AtanMagnitude = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (2691273899802428327031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2428173297977428327030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (2691273899802428327031 : Int) = (263100601825000000000 : Int) * 1 * (2691273899802428327031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P00AtanMagnitude) = N3.frac (263100601825000000000) (2691273899802428327031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P00AtanReduced = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hInt14 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 2691273899802428327031 = (263100601825000000000 : Int) * 2691273899802428327031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P00AtanMagnitude) = q11EdgeS002G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P00AtanIndex_exact : atIdx q11EdgeS002G039082P00AtanReduced = q11EdgeS002G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P00AtanReduced = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2691273899802428327031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2691273899802428327030 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 2691273899802428327031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586469085202428327030 rfl
  have hBridge13 : q11EdgeS002G039082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082P00AtanIndex]
theorem q11EdgeS002G039082P00AtanRatio_exact : (q11EdgeS002G039082P00AtanReduced - (q11EdgeS002G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P00AtanReduced * ((q11EdgeS002G039082P00AtanIndex : Rat) / 4)) = q11EdgeS002G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P00AtanReduced = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 2691273899802428327031) * (2691273899802428327031 : Int) = (263100601825000000000 : Int) * 2691273899802428327031 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082P00AtanReduced - ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (2691273899802428327031) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2691273899802428327031 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082P00AtanReduced * ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P00AtanReduced * ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (2691273899802428327031 : Int) = (263100601825000000000 : Int) * 2691273899802428327031 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P00AtanReduced - ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P00AtanReduced * ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (2691273899802428327031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P00AtanRatio = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hInt35 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2691273899802428327031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 2691273899802428327031 = (263100601825000000000 : Int) * 2691273899802428327031 := rfl
  have hBridge38 : ((q11EdgeS002G039082P00AtanReduced - ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P00AtanReduced * ((q11EdgeS002G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P00AtanDown_exact : rdn q11EdgeS002G039082P00AtanRatio = q11EdgeS002G039082P00AtanDown := by
  have hBridge1 : q11EdgeS002G039082P00AtanRatio = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hInt2 : 0 < (2691273899802428327031 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107488937117 : Int) * 2691273899802428327031 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964409123065329690373 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((107488937117 : Int)+1) * 2691273899802428327031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726864776737098636657 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P00AtanRatio) = N3.frac (107488937117) 1099511627776 := root129_rdn_cert (107488937117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107488937117 : Int) * 1099511627776 = (107488937117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P00AtanRatio) = q11EdgeS002G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P00AtanUp_exact : rup q11EdgeS002G039082P00AtanRatio = q11EdgeS002G039082P00AtanUp := by
  have hBridge1 : q11EdgeS002G039082P00AtanRatio = N3.frac (263100601825000000000) (2691273899802428327031) := rfl
  have hInt2 : 0 < (2691273899802428327031 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107488937118 : Int)-1) * 2691273899802428327031 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 964409123065329690372 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (107488937118 : Int) * 2691273899802428327031 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1726864776737098636658 rfl
  have hBridge5 : (rup q11EdgeS002G039082P00AtanRatio) = N3.frac (107488937118) 1099511627776 := root129_rup_cert (107488937118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P00AtanUp = N3.frac (53744468559) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107488937118 : Int) * 549755813888 = (53744468559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P00AtanRatio) = q11EdgeS002G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P00AtanH0 : Rat := ((8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G039082P00AtanH1 : Rat := ((2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G039082P00AtanH2 : Rat := ((1216128090948134492120778334352506313569934121213328995295044124950485722813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G039082P00AtanH3 : Rat := ((143621553513891313440450859984188595706151759908719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G039082P00AtanH4 : Rat := ((13194199171338039499322735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P00AtanP1 : Rat := ((11553871602542380271689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P00AtanP2 : Rat := ((133491949008035230441399339710673433454912721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P00AtanP3 : Rat := ((1542348838811973718383682038555590576356173098040879065547762255769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P00AtanP4 : Rat := ((17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P00AtanP5 : Rat := ((205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P00AtanP6 : Rat := ((2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P00AtanH6_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 6 0 = q11EdgeS002G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P00AtanH5_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 5 1 = q11EdgeS002G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11553871602542380271689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH6)) = q11EdgeS002G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 5 0 q11EdgeS002G039082P00AtanH6 q11EdgeS002G039082P00AtanH5 q11EdgeS002G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8fb65999dae23b7c : q11EdgeS002G039082P00AtanH4 = N3.frac (13194199171338039499322735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanH4_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 4 2 = q11EdgeS002G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH4 = N3.frac (13194199171338039499322735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fb65999dae23b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11553871602542380271689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11553871602542380271689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH5) = N3.frac (-11553871602542380271689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11553871602542380271689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194199171338039499322735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH5)) = N3.frac (13194199171338039499322735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194199171338039499322735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194199171338039499322735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH5)) = q11EdgeS002G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 4 1 q11EdgeS002G039082P00AtanH5 q11EdgeS002G039082P00AtanH4 q11EdgeS002G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e9cce6bf8014450 : q11EdgeS002G039082P00AtanH3 = N3.frac (143621553513891313440450859984188595706151759908719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanH3_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 3 3 = q11EdgeS002G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH3 = N3.frac (143621553513891313440450859984188595706151759908719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e9cce6bf8014450
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH4 = N3.frac (13194199171338039499322735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fb65999dae23b7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11553871602542380271689 : Int) * (13194199171338039499322735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152444083124010780244848350674774748540794549415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH4) = N3.frac (-152444083124010780244848350674774748540794549415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152444083124010780244848350674774748540794549415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143621553513891313440450859984188595706151759908719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH4)) = N3.frac (143621553513891313440450859984188595706151759908719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143621553513891313440450859984188595706151759908719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143621553513891313440450859984188595706151759908719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH4)) = q11EdgeS002G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 3 2 q11EdgeS002G039082P00AtanH4 q11EdgeS002G039082P00AtanH3 q11EdgeS002G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef711e3af0f744d3 : q11EdgeS002G039082P00AtanH2 = N3.frac (1216128090948134492120778334352506313569934121213328995295044124950485722813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanH2_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 2 4 = q11EdgeS002G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH2 = N3.frac (1216128090948134492120778334352506313569934121213328995295044124950485722813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef711e3af0f744d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH3 = N3.frac (143621553513891313440450859984188595706151759908719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e9cce6bf8014450
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11553871602542380271689 : Int) * (143621553513891313440450859984188595706151759908719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1659384988657169656089366732467243579702443864294988536645794509059956391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH3) = N3.frac (-1659384988657169656089366732467243579702443864294988536645794509059956391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1659384988657169656089366732467243579702443864294988536645794509059956391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216128090948134492120778334352506313569934121213328995295044124950485722813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH3)) = N3.frac (1216128090948134492120778334352506313569934121213328995295044124950485722813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216128090948134492120778334352506313569934121213328995295044124950485722813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216128090948134492120778334352506313569934121213328995295044124950485722813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH3)) = q11EdgeS002G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 2 3 q11EdgeS002G039082P00AtanH3 q11EdgeS002G039082P00AtanH2 q11EdgeS002G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a5097c12fd75a81 : q11EdgeS002G039082P00AtanH1 = N3.frac (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanH1_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 1 5 = q11EdgeS002G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH1 = N3.frac (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5097c12fd75a81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH2 = N3.frac (1216128090948134492120778334352506313569934121213328995295044124950485722813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef711e3af0f744d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11553871602542380271689 : Int) * (1216128090948134492120778334352506313569934121213328995295044124950485722813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14050987815059728247768027638856463536669626340349656358788118765398624084121451966437830485341157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH2) = N3.frac (-14050987815059728247768027638856463536669626340349656358788118765398624084121451966437830485341157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14050987815059728247768027638856463536669626340349656358788118765398624084121451966437830485341157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH2)) = N3.frac (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH2)) = q11EdgeS002G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 1 4 q11EdgeS002G039082P00AtanH2 q11EdgeS002G039082P00AtanH1 q11EdgeS002G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb0da329ec54edab : q11EdgeS002G039082P00AtanH0 = N3.frac (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanH0_exact : hsum (-q11EdgeS002G039082P00AtanDown ^ 2) 0 6 = q11EdgeS002G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge8 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (-11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P00AtanH0 = N3.frac (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0da329ec54edab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P00AtanH1 = N3.frac (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5097c12fd75a81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11553871602542380271689 : Int) * (2453014038673591416918482042986976228829454096981584292930044938269265159192518383310083379926404123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28341809242068604040038105691311792667762427336359184626620121428482158487691910670270543080179707513443141523057549773747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH1) = N3.frac (-28341809242068604040038105691311792667762427336359184626620121428482158487691910670270543080179707513443141523057549773747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28341809242068604040038105691311792667762427336359184626620121428482158487691910670270543080179707513443141523057549773747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH1)) = N3.frac (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P00AtanDown ^ 2)) * q11EdgeS002G039082P00AtanH1)) = q11EdgeS002G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P00AtanDown ^ 2) 0 5 q11EdgeS002G039082P00AtanH1 q11EdgeS002G039082P00AtanH0 q11EdgeS002G039082P00AtanH1_exact hBridge33
theorem q11EdgeS002G039082P00AtanP0_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c461b33f9b24125 : q11EdgeS002G039082P00AtanP1 = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP1_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP1 = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c461b33f9b24125
  have hBridge2 : q11EdgeS002G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP0 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11553871602542380271689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11553871602542380271689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP0 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 0 q11EdgeS002G039082P00AtanP0 q11EdgeS002G039082P00AtanP1 q11EdgeS002G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b6e74554f20ecbf : q11EdgeS002G039082P00AtanP2 = N3.frac (133491949008035230441399339710673433454912721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP2_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP2 = N3.frac (133491949008035230441399339710673433454912721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b6e74554f20ecbf
  have hBridge2 : q11EdgeS002G039082P00AtanP1 = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c461b33f9b24125
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11553871602542380271689 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133491949008035230441399339710673433454912721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP1 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (133491949008035230441399339710673433454912721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133491949008035230441399339710673433454912721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133491949008035230441399339710673433454912721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP1 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 1 q11EdgeS002G039082P00AtanP1 q11EdgeS002G039082P00AtanP2 q11EdgeS002G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e29b2c661bef3d1a : q11EdgeS002G039082P00AtanP3 = N3.frac (1542348838811973718383682038555590576356173098040879065547762255769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP3_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP3 = N3.frac (1542348838811973718383682038555590576356173098040879065547762255769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e29b2c661bef3d1a
  have hBridge2 : q11EdgeS002G039082P00AtanP2 = N3.frac (133491949008035230441399339710673433454912721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b6e74554f20ecbf
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133491949008035230441399339710673433454912721 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1542348838811973718383682038555590576356173098040879065547762255769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP2 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (1542348838811973718383682038555590576356173098040879065547762255769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1542348838811973718383682038555590576356173098040879065547762255769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1542348838811973718383682038555590576356173098040879065547762255769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP2 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 2 q11EdgeS002G039082P00AtanP2 q11EdgeS002G039082P00AtanP3 q11EdgeS002G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c5d258693b1532c : q11EdgeS002G039082P00AtanP4 = N3.frac (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP4_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP4 = N3.frac (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5d258693b1532c
  have hBridge2 : q11EdgeS002G039082P00AtanP3 = N3.frac (1542348838811973718383682038555590576356173098040879065547762255769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e29b2c661bef3d1a
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1542348838811973718383682038555590576356173098040879065547762255769 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP3 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP3 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 3 q11EdgeS002G039082P00AtanP3 q11EdgeS002G039082P00AtanP4 q11EdgeS002G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ee0ffe38c427337 : q11EdgeS002G039082P00AtanP5 = N3.frac (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP5_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP5 = N3.frac (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ee0ffe38c427337
  have hBridge2 : q11EdgeS002G039082P00AtanP4 = N3.frac (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5d258693b1532c
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17820100449963878144637621218828176096516371584784783735096311722777097503827969727623841 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP4 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP4 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 4 q11EdgeS002G039082P00AtanP4 q11EdgeS002G039082P00AtanP5 q11EdgeS002G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c2ec0b0cea5b3c4 : q11EdgeS002G039082P00AtanP6 = N3.frac (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanP6_exact : (q11EdgeS002G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P00AtanP6 = N3.frac (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c2ec0b0cea5b3c4
  have hBridge2 : q11EdgeS002G039082P00AtanP5 = N3.frac (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ee0ffe38c427337
  have hBridge3 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107488937117 : Int) * (107488937117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11553871602542380271689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P00AtanDown ^ 2) = (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanDown) := pow_two q11EdgeS002G039082P00AtanDown
  have hBridge10 : (q11EdgeS002G039082P00AtanDown ^ 2) = N3.frac (11553871602542380271689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205891152543290344544693739759376133754114414254961533185232817249568649182244743523021829406449168209973737449 : Int) * (11553871602542380271689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P00AtanP5 * (q11EdgeS002G039082P00AtanDown ^ 2)) = N3.frac (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P00AtanP5 * (q11EdgeS002G039082P00AtanDown ^ 2)) = q11EdgeS002G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P00AtanDown ^ 2) 5 q11EdgeS002G039082P00AtanP5 q11EdgeS002G039082P00AtanP6 q11EdgeS002G039082P00AtanP5_exact hBridge19
def q11EdgeS002G039082P00AtanSeries : QI := ⟨((15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Rat) / (45045 * 2 ^ 520)), ((15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G039082P00AtanShifted : QI := ⟨((15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Rat) / (45045 * 2 ^ 520)), ((15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G039082P00AtanPositive : QI := ⟨((4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G039082P00AtanValue : QI := ⟨((1619960367671 : Rat) / 1099511627776), ((1619960367673 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_869533d97095d412 : q11EdgeS002G039082P00AtanSeries.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6451346e47fc316 : q11EdgeS002G039082P00AtanSeries.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanSeries_exact : atser q11EdgeS002G039082P00AtanRatio = q11EdgeS002G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P00AtanRatio q11EdgeS002G039082P00AtanDown q11EdgeS002G039082P00AtanUp q11EdgeS002G039082P00AtanH0 q11EdgeS002G039082P00AtanP6 q11EdgeS002G039082P00AtanSeries
    q11EdgeS002G039082P00AtanDown_exact q11EdgeS002G039082P00AtanUp_exact q11EdgeS002G039082P00AtanH0_exact q11EdgeS002G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00AtanDown = N3.frac (107488937117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P00AtanUp = N3.frac (53744468559) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P00AtanH0 = N3.frac (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0da329ec54edab
  have hBridge7 : q11EdgeS002G039082P00AtanP6 = N3.frac (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c2ec0b0cea5b3c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107488937117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107488937117 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (107488937117 : Int) * (8919154018329069659117721825299124351884668144816900287331614548984861851800662828721450606035497878411961349362512514774093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (958710385413011234002017426979876037174894474654636844463847147981916131773133620015359345701171172122410225302261575737678015937709881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) = N3.frac (958710385413011234002017426979876037174894474654636844463847147981916131773133620015359345701171172122410225302261575737678015937709881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107488937117 : Int) * (2378839940584643686730523780001195634592204070429963025396439183863497527518777994465937979672170263097484447740298640815143373781361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) = N3.frac (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat)) = N3.frac (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((958710385413011234002017426979876037174894474654636844463847147981916131773133620015359345701171172122410225302261575737678015937709881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) - ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat))) = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((958710385413011234002017426979876037174894474654636844463847147981916131773133620015359345701171172122410225302261575737678015937709881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (255698976784910781458828317913021659751496333264877734789472925430018286847150904883832581495403933685002851444042433349379515725723939035676237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15067126599961147216734031181767097178594424721446464720216280755508541320129806135989025963364654490342403288670890813940166873095123772946609252964213208186933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) + ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat))) = N3.frac (15067126599961147216734031181767097178594424721446464720216280755508541320129806135989025963364654490342403288670890813940166873095123772946609252964213208186933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53744468559 : Int) * 1099511627776 - (107488937117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G039082P00AtanUp - q11EdgeS002G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15067126599961147216734031181767097178594424721446464720216280755508541320129806135989025963364654490342403288670890813940166873095123772946609252964213208186933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) + ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P00AtanUp - q11EdgeS002G039082P00AtanDown)) = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082P00AtanSeries.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869533d97095d412
  have hBridge52 : q11EdgeS002G039082P00AtanSeries.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6451346e47fc316
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) - ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat))) = q11EdgeS002G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanH0) + ((q11EdgeS002G039082P00AtanDown * q11EdgeS002G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P00AtanUp - q11EdgeS002G039082P00AtanDown)) = q11EdgeS002G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07fc14d92c0c0639 : q11EdgeS002G039082P00AtanShifted.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b93d9efb3363423 : q11EdgeS002G039082P00AtanShifted.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanShifted_exact : atanS q11EdgeS002G039082P00AtanReduced = q11EdgeS002G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P00AtanReduced q11EdgeS002G039082P00AtanRatio q11EdgeS002G039082P00AtanIndex q11EdgeS002G039082P00AtanSeries q11EdgeS002G039082P00AtanShifted
    q11EdgeS002G039082P00AtanIndex_exact q11EdgeS002G039082P00AtanRatio_exact q11EdgeS002G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00AtanSeries.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869533d97095d412
  have hBridge5 : q11EdgeS002G039082P00AtanSeries.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6451346e47fc316
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082P00AtanSeries.lo) = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082P00AtanSeries.hi) = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082P00AtanShifted.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fc14d92c0c0639
  have hBridge17 : q11EdgeS002G039082P00AtanShifted.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b93d9efb3363423
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082P00AtanSeries.lo) = q11EdgeS002G039082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082P00AtanSeries.hi) = q11EdgeS002G039082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_473ddc7dac0aa948 : q11EdgeS002G039082P00AtanPositive.lo = N3.frac (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4100f17100d5e44e : q11EdgeS002G039082P00AtanPositive.hi = N3.frac (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P00AtanPositive_exact : atanP q11EdgeS002G039082P00AtanMagnitude = q11EdgeS002G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P00AtanMagnitude q11EdgeS002G039082P00AtanReduced q11EdgeS002G039082P00AtanShifted q11EdgeS002G039082P00AtanPositive
    q11EdgeS002G039082P00AtanReduced_exact q11EdgeS002G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00AtanMagnitude = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (2691273899802428327031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2428173297977428327030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P00AtanShifted.lo = N3.frac (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fc14d92c0c0639
  have hBridge24 : q11EdgeS002G039082P00AtanShifted.hi = N3.frac (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b93d9efb3363423
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15067126600101766380183015051829681225810457897688910323552624380998992045376131005964162305722973678754898284511785218052530634423449227011082793775835049164853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P00AtanShifted.hi) = N3.frac (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15067126599959375222824911750051587498351287481344386850626755152806450272756576109261175207593809530552640139410453744179659659032012572902629986066695971864523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P00AtanShifted.lo) = N3.frac (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P00AtanPositive.lo = N3.frac (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_473ddc7dac0aa948
  have hBridge46 : q11EdgeS002G039082P00AtanPositive.hi = N3.frac (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4100f17100d5e44e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P00AtanShifted.hi) = q11EdgeS002G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P00AtanShifted.lo) = q11EdgeS002G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P00AtanValue_exact : atanI q11EdgeS002G039082P00AtanArgument = q11EdgeS002G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P00AtanArgument q11EdgeS002G039082P00AtanMagnitude q11EdgeS002G039082P00AtanPositive q11EdgeS002G039082P00AtanValue
    q11EdgeS002G039082P00AtanMagnitude_exact q11EdgeS002G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00AtanArgument = N3.frac (2691273899802428327031) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (2691273899802428327031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691273899802428327031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P00AtanPositive.lo = N3.frac (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_473ddc7dac0aa948
  have hBridge10 : q11EdgeS002G039082P00AtanPositive.hi = N3.frac (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4100f17100d5e44e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619960367671 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2428906982724286474026927177351345384776722258897581306001628308009299995654512394127400618837900674721846853314922169615257225999540947653104651999703087040112748749737951232 rfl
  have hInt13 : (4344891962480929830708510217046665178259313803202169950486846314024575615030053066156254836968051855391884576997060067085084428098213027758119767270787170172445973051653811807 : Int) * 1099511627776 < ((1619960367671 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 520090615929347736667955420520638691455250560382615762843868885508506941526458912366937407338506380455386960415596698356946600422647202948639018505565751359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P00AtanPositive.lo) = N3.frac (1619960367671) 1099511627776 := root129_rdn_cert (1619960367671 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619960367673 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2466068404641548568653235231859959444619454569174549809093371528859823747242186981498564799449809371144069163364249413043030917611846330537304582239161935545878453218101428223 rfl
  have hInt17 : (4344891962483645726516370883861079241026105523021831603368575888436538691679432584913131192708971592070425949155784270670618557360336322440320355641735144717956713193730937249 : Int) * 1099511627776 ≤ (1619960367673 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 482929194012085642041647366012024631612518250105647259752125664657983189938784324995773226726597684033164650366269454929172908810341820064439088266106902854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G039082P00AtanPositive.hi) = N3.frac (1619960367673) 1099511627776 := root129_rup_cert (1619960367673 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P00AtanValue.lo = N3.frac (1619960367671) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082P00AtanValue.hi = N3.frac (1619960367673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619960367671 : Int) * 1099511627776 = (1619960367671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P00AtanPositive.lo) = q11EdgeS002G039082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619960367673 : Int) * 1099511627776 = (1619960367673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P00AtanPositive.hi) = q11EdgeS002G039082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P00 : EV := ⟨⟨((-217725758731 : Rat) / 1099511627776), ((-27215719841 : Rat) / 137438953472)⟩, ⟨((1678326403609 : Rat) / 2199023255552), ((1678326403611 : Rat) / 2199023255552)⟩, ⟨((1619960367671 : Rat) / 1099511627776), ((1619960367673 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082P00AtU_exact : edge q11EdgeS002G039082P00U q11EdgeS002G039082Y = q11EdgeS002G039082P00 := by
  refine q11Edge082_exact q11EdgeS002G039082P00U q11EdgeS002G039082Y q11EdgeS002G039082P00LogArgument q11EdgeS002G039082P00AtanArgument q11EdgeS002G039082P00LogValue q11EdgeS002G039082P00AtanValue q11EdgeS002G039082P00
    q11EdgeS002G039082P00LogArgument_exact q11EdgeS002G039082P00AtanArgument_exact q11EdgeS002G039082P00LogValue_exact q11EdgeS002G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P00U = N3.frac (2691273899802428327031) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (2691273899802428327031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691273899802428327031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P00LogValue.lo = N3.frac (1678326403609) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P00LogValue.hi = N3.frac (1678326403611) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1678326403609 : Int) * (2199023255552 : Int) = (1678326403609 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) = N3.frac (1678326403609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1678326403611 : Int) * (2199023255552 : Int) = (1678326403611 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) = N3.frac (1678326403611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P00AtanValue.lo = N3.frac (1619960367671) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082P00AtanValue.hi = N3.frac (1619960367673) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1678326403609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-520696851943 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-520696851943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2691273899802428327031 : Int) * (-520696851943 : Int) * (2772000690166519267109308989440000 : Int) = (-1401337847343485239551929791771233 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1401337847343485239551929791771233) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1619960367671 : Int) * (4331251078385186354858295296 : Int) = (1331914211459026167498671875 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.lo) = N3.frac (1331914211459026167498671875) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1401337847343485239551929791771233 : Int) * 4331251078385186354858295296 + (1331914211459026167498671875 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (-548912752009708492352779791771233 : Int) * 2772000690166519267109308989440000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.lo)) = N3.frac (-548912752009708492352779791771233) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1678326403611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-520696851941 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-520696851941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2691273899802428327031 : Int) * (-520696851941 : Int) * (2772000690166519267109308989440000 : Int) = (-1401337847338102691752324935117171 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1401337847338102691752324935117171) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1619960367673 : Int) * (4331251078385186354858295296 : Int) = (1331914211460670546260078125 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.hi) = N3.frac (1331914211460670546260078125) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (95586230695397216107217551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1401337847338102691752324935117171 : Int) * 4331251078385186354858295296 + (1331914211460670546260078125 : Int) * 2772000690166519267109308989440000) * (95586230695397216107217551360000 : Int) = (-18928025931147363522271549486799 : Int) * 2772000690166519267109308989440000 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.hi)) = N3.frac (-18928025931147363522271549486799) (95586230695397216107217551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-217725758731 : Int) * 2772000690166519267109308989440000 ≤ (-548912752009708492352779791771233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162658382648595950076140760072192 rfl
  have hInt80 : (-548912752009708492352779791771233 : Int) * 1099511627776 < ((-217725758731 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2609342307517923317033168229367807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.lo))) = N3.frac (-217725758731) 1099511627776 := root129_rdn_cert (-217725758731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (95586230695397216107217551360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-217725758728 : Int)-1) * 95586230695397216107217551360000 < (-18928025931147363522271549486799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58412399274724977597419907710975 rfl
  have hInt84 : (-18928025931147363522271549486799 : Int) * 1099511627776 ≤ (-217725758728 : Int) * 95586230695397216107217551360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37173831420672238509797643649024 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.hi))) = N3.frac (-217725758728) 1099511627776 := root129_rup_cert (-217725758728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P00.g.lo = N3.frac (-217725758731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-217725758731 : Int) * 1099511627776 = (-217725758731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.lo))) = q11EdgeS002G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P00.g.hi = N3.frac (-27215719841) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-217725758728 : Int) * 137438953472 = (-27215719841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P00AtanValue.hi))) = q11EdgeS002G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P00.l.lo = N3.frac (1678326403609) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1678326403609 : Int) * 2199023255552 = (1678326403609 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.lo) = q11EdgeS002G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P00.l.hi = N3.frac (1678326403611) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1678326403611 : Int) * 2199023255552 = (1678326403611 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P00LogValue.hi) = q11EdgeS002G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P00.a.lo = N3.frac (1619960367671) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619960367671 : Int) * 1099511627776 = (1619960367671 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082P00AtanValue.lo = q11EdgeS002G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P00.a.hi = N3.frac (1619960367673) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619960367673 : Int) * 1099511627776 = (1619960367673 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082P00AtanValue.hi = q11EdgeS002G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P00_exact : edge (q11EdgeS002G039082X - pinnedEdge 0) q11EdgeS002G039082Y = q11EdgeS002G039082P00 := by
  rw [q11EdgeS002G039082P00U_exact]
  exact q11EdgeS002G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
