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
def q11EdgeS002G039082P02U : Rat := ((2376133907175259615781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082P02LogArgument : Rat := ((5715234271508642473531393705657703744239961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082P02AtanArgument : Rat := ((2376133907175259615781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082P02U_exact : q11EdgeS002G039082X - pinnedEdge 2 = q11EdgeS002G039082P02U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (16 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (2376133907175259615781 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 2) = N3.frac (2376133907175259615781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P02U = N3.frac (2376133907175259615781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2376133907175259615781 : Int) * 1260559970508674845000 = (2376133907175259615781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 2) = q11EdgeS002G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P02LogArgument_exact : q11EdgeS002G039082P02U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P02LogArgument := by
  have hBridge1 : q11EdgeS002G039082P02U = N3.frac (2376133907175259615781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376133907175259615781 : Int) * (2376133907175259615781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (5646012344827965280200768705657703744239961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082P02U * q11EdgeS002G039082P02U) = N3.frac (5646012344827965280200768705657703744239961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02U ^ 2) = (q11EdgeS002G039082P02U * q11EdgeS002G039082P02U) := pow_two q11EdgeS002G039082P02U
  have hBridge8 : (q11EdgeS002G039082P02U ^ 2) = N3.frac (5646012344827965280200768705657703744239961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5646012344827965280200768705657703744239961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P02U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P02LogArgument = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 = (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P02U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P02AtanArgument_exact : q11EdgeS002G039082P02U / q11EdgeS002G039082Y = q11EdgeS002G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P02U = N3.frac (2376133907175259615781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2376133907175259615781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (2376133907175259615781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P02U / q11EdgeS002G039082Y) = N3.frac (2376133907175259615781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P02AtanArgument = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2376133907175259615781 : Int) * 263100601825000000000 = (2376133907175259615781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P02U / q11EdgeS002G039082Y) = q11EdgeS002G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P02LogK : Int := 2
def q11EdgeS002G039082P02LogDown : Rat := ((494329869327 : Rat) / 549755813888)
def q11EdgeS002G039082P02LogUp : Rat := ((988659738655 : Rat) / 1099511627776)
def q11EdgeS002G039082P02LogY : Rat := ((-55425944561 : Rat) / 1044085683215)
theorem q11EdgeS002G039082P02LogK_exact : logRed q11EdgeS002G039082P02LogArgument = q11EdgeS002G039082P02LogK := by
  have hBridge1 : q11EdgeS002G039082P02LogArgument = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14891164969044998835524703165877265585641 : Int) * 5715234271508642473531393705657703744239961 + (-53559398171486455498679387115913380688444 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P02LogArgument.num = (5715234271508642473531393705657703744239961 : Int) ∧ q11EdgeS002G039082P02LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (14891164969044998835524703165877265585641) (-53559398171486455498679387115913380688444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5715234271508642473531393705657703744239961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5715234271508642473531393705657703744239961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5715234271508642473531393705657703744239961 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5715234271508642473531393705657703744239961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P02LogArgument / pow2z (2 : Int)) = N3.frac (5715234271508642473531393705657703744239961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5715234271508642473531393705657703744239961 : Int) * 3 ≤ (4 : Int) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8278480213455371698840369249999273167280117 rfl
  have hBridge42 : (q11EdgeS002G039082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6356045756995324779858637591743096100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356045756995324779858637591743096099999999 rfl
  have hInt45 : (2 : Int) * 6356045756995324779858637591743096100000000 ≤ (5715234271508642473531393705657703744239961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4433611300535277860876905933486919032719883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5715234271508642473531393705657703744239961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G039082P02LogDown_exact : rdn (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK) = q11EdgeS002G039082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogArgument = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5715234271508642473531393705657703744239961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK) = N3.frac (5715234271508642473531393705657703744239961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988659738654 : Int) * 6356045756995324779858637591743096100000000 ≤ (5715234271508642473531393705657703744239961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3785636169622963828393125968842853656756736 rfl
  have hInt18 : (5715234271508642473531393705657703744239961 : Int) * 1099511627776 < ((988659738654 : Int)+1) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570409587372360951465511622900242443243263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK)) = N3.frac (988659738654) 1099511627776 := root129_rdn_cert (988659738654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P02LogDown = N3.frac (494329869327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988659738654 : Int) * 549755813888 = (494329869327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK)) = q11EdgeS002G039082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P02LogUp_exact : rup (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK) = q11EdgeS002G039082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogArgument = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6356045756995324779858637591743096100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5715234271508642473531393705657703744239961 : Int) * 1 * (6356045756995324779858637591743096100000000 : Int) = (5715234271508642473531393705657703744239961 : Int) * 1589011439248831194964659397935774025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK) = N3.frac (5715234271508642473531393705657703744239961) (6356045756995324779858637591743096100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6356045756995324779858637591743096100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988659738655 : Int)-1) * 6356045756995324779858637591743096100000000 < (5715234271508642473531393705657703744239961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3785636169622963828393125968842853656756735 rfl
  have hInt18 : (5715234271508642473531393705657703744239961 : Int) * 1099511627776 ≤ (988659738655 : Int) * 6356045756995324779858637591743096100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570409587372360951465511622900242443243264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK)) = N3.frac (988659738655) 1099511627776 := root129_rup_cert (988659738655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P02LogUp = N3.frac (988659738655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988659738655 : Int) * 1099511627776 = (988659738655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P02LogArgument / pow2z q11EdgeS002G039082P02LogK)) = q11EdgeS002G039082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P02LogY_exact : logCoordinate q11EdgeS002G039082P02LogDown = q11EdgeS002G039082P02LogY := by
  have hBridge1 : q11EdgeS002G039082P02LogDown = N3.frac (494329869327) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((494329869327 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-55425944561 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P02LogDown - (1 : Rat)) = N3.frac (-55425944561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((494329869327 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1044085683215 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P02LogDown + (1 : Rat)) = N3.frac (1044085683215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55425944561 : Int) * 549755813888 * (1044085683215 : Int) = (-55425944561 : Int) * 549755813888 * (1044085683215 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P02LogDown - (1 : Rat)) / (q11EdgeS002G039082P02LogDown + (1 : Rat))) = N3.frac (-55425944561) (1044085683215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P02LogDown = ((q11EdgeS002G039082P02LogDown - (1 : Rat)) / (q11EdgeS002G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P02LogDown = N3.frac (-55425944561) (1044085683215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt23 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55425944561 : Int) * 1044085683215 = (-55425944561 : Int) * 1044085683215 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P02LogDown = q11EdgeS002G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P02LogH0 : Rat := ((1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188 : Rat) / 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125)
def q11EdgeS002G039082P02LogH1 : Rat := ((326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903 : Rat) / 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125)
def q11EdgeS002G039082P02LogH2 : Rat := ((179910003041874422974640754616253169170660099025899199052984393964551705568 : Rat) / 897738971128334140798499486083515508974447122796160791204141741993333703125)
def q11EdgeS002G039082P02LogH3 : Rat := ((117905159688092806147114978470470652031139996987183 : Rat) / 823526914168233074772742644582958285667081084683125)
def q11EdgeS002G039082P02LogH4 : Rat := ((12018912370814178069442964 : Rat) / 107921376475558799940886275)
def q11EdgeS002G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P02LogP1 : Rat := ((3072035330479045482721 : Rat) / 1090114913894533332736225)
def q11EdgeS002G039082P02LogP2 : Rat := ((9437401071711498195421117640375395909563841 : Rat) / 1188350525495285822182889819023027829245427250625)
def q11EdgeS002G039082P02LogP3 : Rat := ((28992029520198530375594635009991080388828564455651029072411891361 : Rat) / 1295438630776816941989176747595260474710601908796768818476395010091390625)
def q11EdgeS002G039082P02LogP4 : Rat := ((89064538988341334704469875512679015305130471083712875496677268391427743490770854673281 : Rat) / 1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625)
def q11EdgeS002G039082P02LogP5 : Rat := ((273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601 : Rat) / 1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625)
def q11EdgeS002G039082P02LogP6 : Rat := ((840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321 : Rat) / 1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625)
theorem q11EdgeS002G039082P02LogH6_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 6 0 = q11EdgeS002G039082P02LogH6 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P02LogH5_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 5 1 = q11EdgeS002G039082P02LogH5 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1090114913894533332736225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH6)) = q11EdgeS002G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 5 0 q11EdgeS002G039082P02LogH6 q11EdgeS002G039082P02LogH5 q11EdgeS002G039082P02LogH6_exact hBridge32
theorem q11EdgeS002G039082P02LogH4_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 4 2 = q11EdgeS002G039082P02LogH4 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH4 = N3.frac (12018912370814178069442964) (107921376475558799940886275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11991264052839866660098475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (1 : Int) * (11991264052839866660098475 : Int) = (3072035330479045482721 : Int) * 1090114913894533332736225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH5) = N3.frac (3072035330479045482721) (11991264052839866660098475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11991264052839866660098475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107921376475558799940886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11991264052839866660098475 + (3072035330479045482721 : Int) * 9) * (107921376475558799940886275 : Int) = (12018912370814178069442964 : Int) * 9 * 11991264052839866660098475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH5)) = N3.frac (12018912370814178069442964) (107921376475558799940886275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107921376475558799940886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107921376475558799940886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12018912370814178069442964 : Int) * 107921376475558799940886275 = (12018912370814178069442964 : Int) * 107921376475558799940886275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH5)) = q11EdgeS002G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 4 1 q11EdgeS002G039082P02LogH5 q11EdgeS002G039082P02LogH4 q11EdgeS002G039082P02LogH5_exact hBridge32
theorem q11EdgeS002G039082P02LogH3_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 3 3 = q11EdgeS002G039082P02LogH3 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH3 = N3.frac (117905159688092806147114978470470652031139996987183) (823526914168233074772742644582958285667081084683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH4 = N3.frac (12018912370814178069442964) (107921376475558799940886275) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107921376475558799940886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117646702024033296396106092083279755095297297811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (12018912370814178069442964 : Int) * (117646702024033296396106092083279755095297297811875 : Int) = (36922523437072821572698055312985276548957025044 : Int) * 1090114913894533332736225 * 107921376475558799940886275 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH4) = N3.frac (36922523437072821572698055312985276548957025044) (117646702024033296396106092083279755095297297811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117646702024033296396106092083279755095297297811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (823526914168233074772742644582958285667081084683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117646702024033296396106092083279755095297297811875 + (36922523437072821572698055312985276548957025044 : Int) * 7) * (823526914168233074772742644582958285667081084683125 : Int) = (117905159688092806147114978470470652031139996987183 : Int) * 7 * 117646702024033296396106092083279755095297297811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH4)) = N3.frac (117905159688092806147114978470470652031139996987183) (823526914168233074772742644582958285667081084683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (823526914168233074772742644582958285667081084683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823526914168233074772742644582958285667081084683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117905159688092806147114978470470652031139996987183 : Int) * 823526914168233074772742644582958285667081084683125 = (117905159688092806147114978470470652031139996987183 : Int) * 823526914168233074772742644582958285667081084683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH4)) = q11EdgeS002G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 3 2 q11EdgeS002G039082P02LogH4 q11EdgeS002G039082P02LogH3 q11EdgeS002G039082P02LogH4_exact hBridge32
theorem q11EdgeS002G039082P02LogH2_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 2 4 = q11EdgeS002G039082P02LogH2 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH2 = N3.frac (179910003041874422974640754616253169170660099025899199052984393964551705568) (897738971128334140798499486083515508974447122796160791204141741993333703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH3 = N3.frac (117905159688092806147114978470470652031139996987183) (823526914168233074772742644582958285667081084683125) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (823526914168233074772742644582958285667081084683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (117905159688092806147114978470470652031139996987183 : Int) * (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) = (362208816207594814940857399550067375770674466667040812156045565884964943 : Int) * 1090114913894533332736225 * 823526914168233074772742644582958285667081084683125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH3) = N3.frac (362208816207594814940857399550067375770674466667040812156045565884964943) (897738971128334140798499486083515508974447122796160791204141741993333703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 897738971128334140798499486083515508974447122796160791204141741993333703125 + (362208816207594814940857399550067375770674466667040812156045565884964943 : Int) * 5) * (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) = (179910003041874422974640754616253169170660099025899199052984393964551705568 : Int) * 5 * 897738971128334140798499486083515508974447122796160791204141741993333703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH3)) = N3.frac (179910003041874422974640754616253169170660099025899199052984393964551705568) (897738971128334140798499486083515508974447122796160791204141741993333703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179910003041874422974640754616253169170660099025899199052984393964551705568 : Int) * 897738971128334140798499486083515508974447122796160791204141741993333703125 = (179910003041874422974640754616253169170660099025899199052984393964551705568 : Int) * 897738971128334140798499486083515508974447122796160791204141741993333703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH3)) = q11EdgeS002G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 2 3 q11EdgeS002G039082P02LogH3 q11EdgeS002G039082P02LogH2 q11EdgeS002G039082P02LogH3_exact hBridge32
theorem q11EdgeS002G039082P02LogH1_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 1 5 = q11EdgeS002G039082P02LogH1 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH1 = N3.frac (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903) (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH2 = N3.frac (179910003041874422974640754616253169170660099025899199052984393964551705568) (897738971128334140798499486083515508974447122796160791204141741993333703125) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (897738971128334140798499486083515508974447122796160791204141741993333703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (179910003041874422974640754616253169170660099025899199052984393964551705568 : Int) * (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) = (552689885651230771054991403569540440953437332166565866877546143889165782179082028196186423490528 : Int) * 1090114913894533332736225 * 897738971128334140798499486083515508974447122796160791204141741993333703125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH2) = N3.frac (552689885651230771054991403569540440953437332166565866877546143889165782179082028196186423490528) (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 + (552689885651230771054991403569540440953437332166565866877546143889165782179082028196186423490528 : Int) * 3) * (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) = (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903 : Int) * 3 * 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH2)) = N3.frac (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903) (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903 : Int) * 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 = (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903 : Int) * 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH2)) = q11EdgeS002G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 1 4 q11EdgeS002G039082P02LogH2 q11EdgeS002G039082P02LogH1 q11EdgeS002G039082P02LogH2_exact hBridge32
theorem q11EdgeS002G039082P02LogH0_exact : hsum (q11EdgeS002G039082P02LogY ^ 2) 0 6 = q11EdgeS002G039082P02LogH0 := by
  have hBridge1 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt2 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge6 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge8 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P02LogH0 = N3.frac (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188) (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P02LogH1 = N3.frac (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903) (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125) := rfl
  have hInt19 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3072035330479045482721 : Int) * (326765570289428203271756468203327176606213499714987042815173993696199865626154940817645242451224903 : Int) * (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) = (1003835376713257336305159450796032998939454323543006690519389932575578594538602025898042000763706755396399104955371401063 : Int) * 1090114913894533332736225 * 978638641211330917502104430399272908495780187148461430844889342656932099531927576368347168083203125 := rfl
  have hBridge23 : ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH1) = N3.frac (1003835376713257336305159450796032998939454323543006690519389932575578594538602025898042000763706755396399104955371401063) (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 + (1003835376713257336305159450796032998939454323543006690519389932575578594538602025898042000763706755396399104955371401063 : Int) * 1) * (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) = (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188 : Int) * 1 * 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH1)) = N3.frac (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188) (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188 : Int) * 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 = (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188 : Int) * 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P02LogY ^ 2) * q11EdgeS002G039082P02LogH1)) = q11EdgeS002G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 0 5 q11EdgeS002G039082P02LogH1 q11EdgeS002G039082P02LogH0 q11EdgeS002G039082P02LogH1_exact hBridge32
theorem q11EdgeS002G039082P02LogP0_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P02LogP0 := by
  have hBridge1 : q11EdgeS002G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P02LogP1_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P02LogP1 := by
  have hBridge1 : q11EdgeS002G039082P02LogP1 = N3.frac (3072035330479045482721) (1090114913894533332736225) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3072035330479045482721 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP0 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3072035330479045482721 : Int) * 1090114913894533332736225 = (3072035330479045482721 : Int) * 1090114913894533332736225 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP0 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 0 q11EdgeS002G039082P02LogP0 q11EdgeS002G039082P02LogP1 q11EdgeS002G039082P02LogP0_exact hBridge19
theorem q11EdgeS002G039082P02LogP2_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P02LogP2 := by
  have hBridge1 : q11EdgeS002G039082P02LogP2 = N3.frac (9437401071711498195421117640375395909563841) (1188350525495285822182889819023027829245427250625) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP1 = N3.frac (3072035330479045482721) (1090114913894533332736225) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1188350525495285822182889819023027829245427250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3072035330479045482721 : Int) * (3072035330479045482721 : Int) * (1188350525495285822182889819023027829245427250625 : Int) = (9437401071711498195421117640375395909563841 : Int) * 1090114913894533332736225 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP1 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (9437401071711498195421117640375395909563841) (1188350525495285822182889819023027829245427250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188350525495285822182889819023027829245427250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188350525495285822182889819023027829245427250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9437401071711498195421117640375395909563841 : Int) * 1188350525495285822182889819023027829245427250625 = (9437401071711498195421117640375395909563841 : Int) * 1188350525495285822182889819023027829245427250625 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP1 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 1 q11EdgeS002G039082P02LogP1 q11EdgeS002G039082P02LogP2 q11EdgeS002G039082P02LogP1_exact hBridge19
theorem q11EdgeS002G039082P02LogP3_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P02LogP3 := by
  have hBridge1 : q11EdgeS002G039082P02LogP3 = N3.frac (28992029520198530375594635009991080388828564455651029072411891361) (1295438630776816941989176747595260474710601908796768818476395010091390625) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP2 = N3.frac (9437401071711498195421117640375395909563841) (1188350525495285822182889819023027829245427250625) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1188350525495285822182889819023027829245427250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1295438630776816941989176747595260474710601908796768818476395010091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9437401071711498195421117640375395909563841 : Int) * (3072035330479045482721 : Int) * (1295438630776816941989176747595260474710601908796768818476395010091390625 : Int) = (28992029520198530375594635009991080388828564455651029072411891361 : Int) * 1188350525495285822182889819023027829245427250625 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP2 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (28992029520198530375594635009991080388828564455651029072411891361) (1295438630776816941989176747595260474710601908796768818476395010091390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1295438630776816941989176747595260474710601908796768818476395010091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1295438630776816941989176747595260474710601908796768818476395010091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28992029520198530375594635009991080388828564455651029072411891361 : Int) * 1295438630776816941989176747595260474710601908796768818476395010091390625 = (28992029520198530375594635009991080388828564455651029072411891361 : Int) * 1295438630776816941989176747595260474710601908796768818476395010091390625 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP2 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 2 q11EdgeS002G039082P02LogP2 q11EdgeS002G039082P02LogP3 q11EdgeS002G039082P02LogP2_exact hBridge19
theorem q11EdgeS002G039082P02LogP4_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P02LogP4 := by
  have hBridge1 : q11EdgeS002G039082P02LogP4 = N3.frac (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281) (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP3 = N3.frac (28992029520198530375594635009991080388828564455651029072411891361) (1295438630776816941989176747595260474710601908796768818476395010091390625) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1295438630776816941989176747595260474710601908796768818476395010091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28992029520198530375594635009991080388828564455651029072411891361 : Int) * (3072035330479045482721 : Int) * (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 : Int) = (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281 : Int) * 1295438630776816941989176747595260474710601908796768818476395010091390625 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP3 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281) (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281 : Int) * 1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 = (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281 : Int) * 1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP3 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 3 q11EdgeS002G039082P02LogP3 q11EdgeS002G039082P02LogP4 q11EdgeS002G039082P02LogP3_exact hBridge19
theorem q11EdgeS002G039082P02LogP5_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P02LogP5 := by
  have hBridge1 : q11EdgeS002G039082P02LogP5 = N3.frac (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601) (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP4 = N3.frac (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281) (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89064538988341334704469875512679015305130471083712875496677268391427743490770854673281 : Int) * (3072035330479045482721 : Int) * (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 : Int) = (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601 : Int) * 1412176971444921958877495570561721368680779490834720679429854751308704328328899821599346562890625 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP4 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601) (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601 : Int) * 1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 = (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601 : Int) * 1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP4 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 4 q11EdgeS002G039082P02LogP4 q11EdgeS002G039082P02LogP5 q11EdgeS002G039082P02LogP4_exact hBridge19
theorem q11EdgeS002G039082P02LogP6_exact : (q11EdgeS002G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P02LogP6 := by
  have hBridge1 : q11EdgeS002G039082P02LogP6 = N3.frac (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321) (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625) := rfl
  have hBridge2 : q11EdgeS002G039082P02LogP5 = N3.frac (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601) (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625) := rfl
  have hBridge3 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hInt4 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge8 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge10 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge9.trans hBridge8
  have hInt11 : (1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273609410465013003384479866170271999358345633671482514729867232549627031813944773049542928703089635385877601 : Int) * (3072035330479045482721 : Int) * (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 : Int) = (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321 : Int) * 1539435177630523958173505546717467012674090763441897267786630033125008918196433522113610792695776021472902256076650390625 * 1090114913894533332736225 := rfl
  have hBridge15 : (q11EdgeS002G039082P02LogP5 * (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321) (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321 : Int) * 1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 = (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321 : Int) * 1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 := rfl
  have hBridge19 : (q11EdgeS002G039082P02LogP5 * (q11EdgeS002G039082P02LogY ^ 2)) = q11EdgeS002G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02LogY ^ 2) 5 q11EdgeS002G039082P02LogP5 q11EdgeS002G039082P02LogP6 q11EdgeS002G039082P02LogP5_exact hBridge19
def q11EdgeS002G039082P02LogPositive : QI := ⟨((1407400394689 : Rat) / 1099511627776), ((1407400394691 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P02LogPositive_exact : logPos q11EdgeS002G039082P02LogArgument q11EdgeS002G039082P02LogK = q11EdgeS002G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P02LogArgument q11EdgeS002G039082P02LogK q11EdgeS002G039082P02LogDown q11EdgeS002G039082P02LogUp q11EdgeS002G039082P02LogY q11EdgeS002G039082P02LogH0 q11EdgeS002G039082P02LogP6 q11EdgeS002G039082P02LogPositive
    q11EdgeS002G039082P02LogDown_exact q11EdgeS002G039082P02LogUp_exact q11EdgeS002G039082P02LogY_exact q11EdgeS002G039082P02LogH0_exact q11EdgeS002G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02LogDown = N3.frac (494329869327) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G039082P02LogUp = N3.frac (988659738655) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082P02LogY = N3.frac (-55425944561) (1044085683215) := rfl
  have hBridge7 : q11EdgeS002G039082P02LogH0 = N3.frac (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188) (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125) := rfl
  have hBridge8 : q11EdgeS002G039082P02LogP6 = N3.frac (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321) (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (494329869327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494329869326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1044085683215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044085683214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55425944561 : Int) * 1 < (0 : Int) * 1044085683215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55425944560 rfl
  have hBridge16 : q11EdgeS002G039082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082P02LogY) = N3.frac (55425944561) (1044085683215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55425944561) (1044085683215))
  have hInt18 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55425944561 : Int) * (1067832413474666360350544503326000672782084353388777813266654002888206758904667032850630321338936489636117662566074092104188 : Int) * (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) = (-59185620149685687066760928167510193399468509004951931557664375074050481699755568046943401984437509165271408628660127628385131923921468 : Int) * 1044085683215 * 1066828578097953103014239343875204639783144899065234806576134612955631180310128430824732279338172782880721263461118720703125 := rfl
  have hBridge22 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0) = N3.frac (-59185620149685687066760928167510193399468509004951931557664375074050481699755568046943401984437509165271408628660127628385131923921468) (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59185620149685687066760928167510193399468509004951931557664375074050481699755568046943401984437509165271408628660127628385131923921468 : Int) * (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) = (-118371240299371374133521856335020386798937018009903863115328750148100963399511136093886803968875018330542817257320255256770263847842936 : Int) * 1 * 1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) = N3.frac (-118371240299371374133521856335020386798937018009903863115328750148100963399511136093886803968875018330542817257320255256770263847842936) (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1752144131188561495833689856158154188026874789952815614352114565601162360990076019138651673453937163044169481770592095685288152050991171779399952445068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55425944561 : Int) * (840537775700063027419752105836607541987618544502520385069515517402260461388448774520849315392315523591217834195202948477266432321 : Int) * (1752144131188561495833689856158154188026874789952815614352114565601162360990076019138651673453937163044169481770592095685288152050991171779399952445068359375 : Int) = (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1044085683215 * 1678161246108914250785941762826736040033532900523075212726246524793137459542725542130593205247370127874825867406807966155038675429914746337890625 := rfl
  have hBridge32 : ((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) = N3.frac (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081) (1752144131188561495833689856158154188026874789952815614352114565601162360990076019138651673453937163044169481770592095685288152050991171779399952445068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1044085683215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55425944561 : Int) * (-55425944561 : Int) * (1090114913894533332736225 : Int) = (3072035330479045482721 : Int) * 1044085683215 * 1044085683215 := rfl
  have hBridge37 : (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) = N3.frac (3072035330479045482721) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082P02LogY ^ 2) = (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogY) := pow_two q11EdgeS002G039082P02LogY
  have hBridge39 : (q11EdgeS002G039082P02LogY ^ 2) = N3.frac (3072035330479045482721) (1090114913894533332736225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1090114913894533332736225 - (3072035330479045482721 : Int) * 1) * (1090114913894533332736225 : Int) = (1087042878564054287253504 : Int) * 1 * 1090114913894533332736225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2)) = N3.frac (1087042878564054287253504) (1090114913894533332736225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1752144131188561495833689856158154188026874789952815614352114565601162360990076019138651673453937163044169481770592095685288152050991171779399952445068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1090114913894533332736225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1747206441953696542719410969763956595400534033491888535780153067985106695031187750810838236062753301912588998454927899285037701815661450308983193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1087042878564054287253504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1090114913894533332736225 * (1747206441953696542719410969763956595400534033491888535780153067985106695031187750810838236062753301912588998454927899285037701815661450308983193600000000000 : Int) = (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1752144131188561495833689856158154188026874789952815614352114565601162360990076019138651673453937163044169481770592095685288152050991171779399952445068359375 * (1087042878564054287253504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))) = N3.frac (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081) (1747206441953696542719410969763956595400534033491888535780153067985106695031187750810838236062753301912588998454927899285037701815661450308983193600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1747206441953696542719410969763956595400534033491888535780153067985106695031187750810838236062753301912588998454927899285037701815661450308983193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * (873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 : Int) = (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1 * 1747206441953696542719410969763956595400534033491888535780153067985106695031187750810838236062753301912588998454927899285037701815661450308983193600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2)))) = N3.frac (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081) (873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G039082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((988659738655 : Int) * 549755813888 - (494329869327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988659738654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (494329869327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (988659738654 : Int) = (1 : Int) * 1099511627776 * (494329869327 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) / q11EdgeS002G039082P02LogDown) = N3.frac (1) (988659738654) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-118371240299371374133521856335020386798937018009903863115328750148100963399511136093886803968875018330542817257320255256770263847842936 : Int) * 873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 - (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875) * (5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000 : Int) = (-612736256162981477512892109514773571483250830468456072037130211484273330483494815794127408895316604400459002240596650082171519992079186228024785604078677981 : Int) * 1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 * 873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) = N3.frac (-612736256162981477512892109514773571483250830468456072037130211484273330483494815794127408895316604400459002240596650082171519992079186228024785604078677981) (5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-612736256162981477512892109514773571483250830468456072037130211484273330483494815794127408895316604400459002240596650082171519992079186228024785604078677981 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000) * (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Int) = (360367860833648272877846749371793790026057545596882555037961349864903546386718972065993518176435775942632415477827731333533685655915708519687049261847215095021082679 : Int) * 5765781258447198590974056200221056764821762310523232168074505124350852093602919577675766179007085896311543694901262067640624415991682786019644538880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogK : Rat) * L2.lo)) = N3.frac (360367860833648272877846749371793790026057545596882555037961349864903546386718972065993518176435775942632415477827731333533685655915708519687049261847215095021082679) (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-118371240299371374133521856335020386798937018009903863115328750148100963399511136093886803968875018330542817257320255256770263847842936 : Int) * 873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 + (46587600157377946321973003094462814146520225196012206187635339198666919068998442862380983493569284175986527304577808674444708646650004556081 : Int) * 1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875) * (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) = (-3063681280814904312782850160629410607198049917796546689850788120615758268485086966953978490579354104857384435630227635300055497825023417789353249120092688559 : Int) * 1113860444836688350753651361223476362025922811381867897878441882281589771375657298282036467792260358043735716212780155093549030810546875 * 873603220976848271359705484881978297700267016745944267890076533992553347515593875405419118031376650956294499227463949642518850907830725154491596800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) = N3.frac (-3063681280814904312782850160629410607198049917796546689850788120615758268485086966953978490579354104857384435630227635300055497825023417789353249120092688559) (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988659738654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3063681280814904312782850160629410607198049917796546689850788120615758268485086966953978490579354104857384435630227635300055497825023417789353249120092688559 : Int) * 988659738654 + (1 : Int) * 28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000) * (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) = (-3063681280785744729191952859128878129946754140136628093101954601750812435843038296898685141845639431403992493171011815482601614436896326541177735520092688559 : Int) * 28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 * 988659738654 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) / q11EdgeS002G039082P02LogDown)) = N3.frac (-3063681280785744729191952859128878129946754140136628093101954601750812435843038296898685141845639431403992493171011815482601614436896326541177735520092688559) (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3063681280785744729191952859128878129946754140136628093101954601750812435843038296898685141845639431403992493171011815482601614436896326541177735520092688559 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000) * (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Int) = (360367860833933064464078834342784627070776691829381215533390198290448336799367222391339811375331994559576362546402363109816609703498835719641662901107151903675344841 : Int) * 28828906292235992954870281001105283824108811552616160840372525621754260468014597888378830895035429481557718474506310338203122079958413930098222694400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) / q11EdgeS002G039082P02LogDown)) + ((q11EdgeS002G039082P02LogK : Rat) * L2.hi)) = N3.frac (360367860833933064464078834342784627070776691829381215533390198290448336799367222391339811375331994559576362546402363109816609703498835719641662901107151903675344841) (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407400394689 : Int) * 281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 ≤ (360367860833648272877846749371793790026057545596882555037961349864903546386718972065993518176435775942632415477827731333533685655915708519687049261847215095021082679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223593581210428152355255460389855797549237635455167424168014621022916879786610692716355448162422823611916707154291710118465907326780393226717537739029129425168891904 rfl
  have hInt115 : (360367860833648272877846749371793790026057545596882555037961349864903546386718972065993518176435775942632415477827731333533685655915708519687049261847215095021082679 : Int) * 1099511627776 < ((1407400394689 : Int)+1) * 281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57938706799688966344649627511562989795574977363349771538748324502027070096344364787344072296907542418920387323308976778048956735313492809397918260970870574831108095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogK : Rat) * L2.lo))) = N3.frac (1407400394689) 1099511627776 := root129_rdn_cert (1407400394689 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407400394691 : Int)-1) * 281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 < (360367860833933064464078834342784627070776691829381215533390198290448336799367222391339811375331994559576362546402363109816609703498835719641662901107151903675344841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255192953755259850627831351108346789052004975705209968021178921705609384043480061218795385710287113499956493157343113493049709559244783014466462205375563166033903615 rfl
  have hInt119 : (360367860833933064464078834342784627070776691829381215533390198290448336799367222391339811375331994559576362546402363109816609703498835719641662901107151903675344841 : Int) * 1099511627776 ≤ (1407400394691 : Int) * 281532288010117118699905087901418787344812612818517195706762945524943949882955057503699520459330366030837094477600686896514864062093886036115456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26339334254857268072073736793071998292807637113307227685584023819334565839474996284904134749043252530880601320257573403465154502849103021648993794624436833966096384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) / q11EdgeS002G039082P02LogDown)) + ((q11EdgeS002G039082P02LogK : Rat) * L2.hi))) = N3.frac (1407400394691) 1099511627776 := root129_rup_cert (1407400394691 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082P02LogPositive.lo = N3.frac (1407400394689) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G039082P02LogPositive.hi = N3.frac (1407400394691) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407400394689 : Int) * 1099511627776 = (1407400394689 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogK : Rat) * L2.lo))) = q11EdgeS002G039082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407400394691 : Int) * 1099511627776 = (1407400394691 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082P02LogY * q11EdgeS002G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P02LogY) * q11EdgeS002G039082P02LogP6) / ((1 : Rat) - (q11EdgeS002G039082P02LogY ^ 2))))) + ((q11EdgeS002G039082P02LogUp - q11EdgeS002G039082P02LogDown) / q11EdgeS002G039082P02LogDown)) + ((q11EdgeS002G039082P02LogK : Rat) * L2.hi))) = q11EdgeS002G039082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082P02LogValue : QI := ⟨((1407400394689 : Rat) / 1099511627776), ((1407400394691 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P02LogValue_exact : logI q11EdgeS002G039082P02LogArgument = q11EdgeS002G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P02LogArgument q11EdgeS002G039082P02LogK q11EdgeS002G039082P02LogPositive q11EdgeS002G039082P02LogValue q11EdgeS002G039082P02LogK_exact q11EdgeS002G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02LogArgument = N3.frac (5715234271508642473531393705657703744239961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (5715234271508642473531393705657703744239961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5715234271508642473531393705657703744239960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P02LogPositive.lo = N3.frac (1407400394689) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P02LogPositive.hi = N3.frac (1407400394691) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082P02LogValue.lo = N3.frac (1407400394689) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P02LogValue.hi = N3.frac (1407400394691) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1407400394689 : Int) * 1099511627776 = (1407400394689 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P02LogPositive.lo = q11EdgeS002G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1407400394691 : Int) * 1099511627776 = (1407400394691 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082P02LogPositive.hi = q11EdgeS002G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P02AtanMagnitude : Rat := ((2376133907175259615781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082P02AtanReduced : Rat := ((263100601825000000000 : Rat) / 2376133907175259615781)
def q11EdgeS002G039082P02AtanRatio : Rat := ((263100601825000000000 : Rat) / 2376133907175259615781)
def q11EdgeS002G039082P02AtanDown : Rat := ((121744894135 : Rat) / 1099511627776)
def q11EdgeS002G039082P02AtanUp : Rat := ((15218111767 : Rat) / 137438953472)
def q11EdgeS002G039082P02AtanIndex : Nat := 0
theorem q11EdgeS002G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P02AtanArgument = q11EdgeS002G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P02AtanArgument = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (2376133907175259615781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376133907175259615781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P02AtanMagnitude = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2376133907175259615781 : Int) * 263100601825000000000 = (2376133907175259615781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082P02AtanArgument = q11EdgeS002G039082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P02AtanMagnitude = q11EdgeS002G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P02AtanMagnitude = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (2376133907175259615781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2113033305350259615780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (2376133907175259615781 : Int) = (263100601825000000000 : Int) * 1 * (2376133907175259615781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P02AtanMagnitude) = N3.frac (263100601825000000000) (2376133907175259615781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P02AtanReduced = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hInt14 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 2376133907175259615781 = (263100601825000000000 : Int) * 2376133907175259615781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P02AtanMagnitude) = q11EdgeS002G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P02AtanIndex_exact : atIdx q11EdgeS002G039082P02AtanReduced = q11EdgeS002G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P02AtanReduced = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2376133907175259615781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376133907175259615780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 2376133907175259615781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271329092575259615780 rfl
  have hBridge13 : q11EdgeS002G039082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082P02AtanIndex]
theorem q11EdgeS002G039082P02AtanRatio_exact : (q11EdgeS002G039082P02AtanReduced - (q11EdgeS002G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P02AtanReduced * ((q11EdgeS002G039082P02AtanIndex : Rat) / 4)) = q11EdgeS002G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P02AtanReduced = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 2376133907175259615781) * (2376133907175259615781 : Int) = (263100601825000000000 : Int) * 2376133907175259615781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082P02AtanReduced - ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (2376133907175259615781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2376133907175259615781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082P02AtanReduced * ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P02AtanReduced * ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (2376133907175259615781 : Int) = (263100601825000000000 : Int) * 2376133907175259615781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P02AtanReduced - ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P02AtanReduced * ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (2376133907175259615781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P02AtanRatio = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hInt35 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2376133907175259615781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 2376133907175259615781 = (263100601825000000000 : Int) * 2376133907175259615781 := rfl
  have hBridge38 : ((q11EdgeS002G039082P02AtanReduced - ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P02AtanReduced * ((q11EdgeS002G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P02AtanDown_exact : rdn q11EdgeS002G039082P02AtanRatio = q11EdgeS002G039082P02AtanDown := by
  have hBridge1 : q11EdgeS002G039082P02AtanRatio = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hInt2 : 0 < (2376133907175259615781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121744894135 : Int) * 2376133907175259615781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1815087476801379655565 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((121744894135 : Int)+1) * 2376133907175259615781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561046430373879960215 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P02AtanRatio) = N3.frac (121744894135) 1099511627776 := root129_rdn_cert (121744894135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121744894135 : Int) * 1099511627776 = (121744894135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P02AtanRatio) = q11EdgeS002G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P02AtanUp_exact : rup q11EdgeS002G039082P02AtanRatio = q11EdgeS002G039082P02AtanUp := by
  have hBridge1 : q11EdgeS002G039082P02AtanRatio = N3.frac (263100601825000000000) (2376133907175259615781) := rfl
  have hInt2 : 0 < (2376133907175259615781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121744894136 : Int)-1) * 2376133907175259615781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1815087476801379655564 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (121744894136 : Int) * 2376133907175259615781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561046430373879960216 rfl
  have hBridge5 : (rup q11EdgeS002G039082P02AtanRatio) = N3.frac (121744894136) 1099511627776 := root129_rup_cert (121744894136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P02AtanUp = N3.frac (15218111767) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121744894136 : Int) * 137438953472 = (15218111767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P02AtanRatio) = q11EdgeS002G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P02AtanH0 : Rat := ((1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G039082P02AtanH1 : Rat := ((489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G039082P02AtanH2 : Rat := ((1213803494241328532309336548212006753303969010884063361972588954268905595893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G039082P02AtanH3 : Rat := ((143322779375633573120642861435660464977031692048799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G039082P02AtanH4 : Rat := ((13164787642529439705183911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P02AtanP1 : Rat := ((14821819247942357398225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P02AtanP2 : Rat := ((219686325818674549055016334739139391233150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P02AtanP3 : Rat := ((3256151012528966497636782563301481278785026078873161572344532640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P02AtanP4 : Rat := ((48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P02AtanP5 : Rat := ((715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P02AtanP6 : Rat := ((10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P02AtanH6_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 6 0 = q11EdgeS002G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P02AtanH5_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 5 1 = q11EdgeS002G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14821819247942357398225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH6)) = q11EdgeS002G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 5 0 q11EdgeS002G039082P02AtanH6 q11EdgeS002G039082P02AtanH5 q11EdgeS002G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87998f9635d379a9 : q11EdgeS002G039082P02AtanH4 = N3.frac (13164787642529439705183911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanH4_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 4 2 = q11EdgeS002G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH4 = N3.frac (13164787642529439705183911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87998f9635d379a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14821819247942357398225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14821819247942357398225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH5) = N3.frac (-14821819247942357398225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14821819247942357398225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164787642529439705183911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH5)) = N3.frac (13164787642529439705183911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164787642529439705183911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164787642529439705183911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH5)) = q11EdgeS002G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 4 1 q11EdgeS002G039082P02AtanH5 q11EdgeS002G039082P02AtanH4 q11EdgeS002G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ce1d91b461cccd9 : q11EdgeS002G039082P02AtanH3 = N3.frac (143322779375633573120642861435660464977031692048799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanH3_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 3 3 = q11EdgeS002G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH3 = N3.frac (143322779375633573120642861435660464977031692048799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ce1d91b461cccd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH4 = N3.frac (13164787642529439705183911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87998f9635d379a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14821819247942357398225 : Int) * (13164787642529439705183911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-195126102875116540217419571893079138415089957975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH4) = N3.frac (-195126102875116540217419571893079138415089957975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-195126102875116540217419571893079138415089957975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143322779375633573120642861435660464977031692048799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH4)) = N3.frac (143322779375633573120642861435660464977031692048799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143322779375633573120642861435660464977031692048799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143322779375633573120642861435660464977031692048799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH4)) = q11EdgeS002G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 3 2 q11EdgeS002G039082P02AtanH4 q11EdgeS002G039082P02AtanH3 q11EdgeS002G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1fee5aa9fda7c25 : q11EdgeS002G039082P02AtanH2 = N3.frac (1213803494241328532309336548212006753303969010884063361972588954268905595893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanH2_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 2 4 = q11EdgeS002G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH2 = N3.frac (1213803494241328532309336548212006753303969010884063361972588954268905595893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1fee5aa9fda7c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH3 = N3.frac (143322779375633573120642861435660464977031692048799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ce1d91b461cccd9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14821819247942357398225 : Int) * (143322779375633573120642861435660464977031692048799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2124304330018361618377723960567155632895465930148115201136828645375981775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH3) = N3.frac (-2124304330018361618377723960567155632895465930148115201136828645375981775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2124304330018361618377723960567155632895465930148115201136828645375981775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213803494241328532309336548212006753303969010884063361972588954268905595893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH3)) = N3.frac (1213803494241328532309336548212006753303969010884063361972588954268905595893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213803494241328532309336548212006753303969010884063361972588954268905595893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213803494241328532309336548212006753303969010884063361972588954268905595893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH3)) = q11EdgeS002G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 2 3 q11EdgeS002G039082P02AtanH3 q11EdgeS002G039082P02AtanH2 q11EdgeS002G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d259a6356f752b85 : q11EdgeS002G039082P02AtanH1 = N3.frac (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanH1_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 1 5 = q11EdgeS002G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH1 = N3.frac (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d259a6356f752b85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH2 = N3.frac (1213803494241328532309336548212006753303969010884063361972588954268905595893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1fee5aa9fda7c25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14821819247942357398225 : Int) * (1213803494241328532309336548212006753303969010884063361972588954268905595893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3598155198833162721164491586812749874612743537352524096743115901141400621109018187386974145097985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH2) = N3.frac (-3598155198833162721164491586812749874612743537352524096743115901141400621109018187386974145097985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3598155198833162721164491586812749874612743537352524096743115901141400621109018187386974145097985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH2)) = N3.frac (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH2)) = q11EdgeS002G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 1 4 q11EdgeS002G039082P02AtanH2 q11EdgeS002G039082P02AtanH1 q11EdgeS002G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41a5fe3407fa0000 : q11EdgeS002G039082P02AtanH0 = N3.frac (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanH0_exact : hsum (-q11EdgeS002G039082P02AtanDown ^ 2) 0 6 = q11EdgeS002G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge8 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (-14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P02AtanH0 = N3.frac (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41a5fe3407fa0000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P02AtanH1 = N3.frac (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d259a6356f752b85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14821819247942357398225 : Int) * (489814850098897066312085522538353788598612001127034265761023495505791356034218948867917267937251071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7259947173123833038687469530020966688439209189788221846513583926499937621672148529634706245441168738207061668826154748975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH1) = N3.frac (-7259947173123833038687469530020966688439209189788221846513583926499937621672148529634706245441168738207061668826154748975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7259947173123833038687469530020966688439209189788221846513583926499937621672148529634706245441168738207061668826154748975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH1)) = N3.frac (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P02AtanDown ^ 2)) * q11EdgeS002G039082P02AtanH1)) = q11EdgeS002G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P02AtanDown ^ 2) 0 5 q11EdgeS002G039082P02AtanH1 q11EdgeS002G039082P02AtanH0 q11EdgeS002G039082P02AtanH1_exact hBridge33
theorem q11EdgeS002G039082P02AtanP0_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f69f7302cbd65fac : q11EdgeS002G039082P02AtanP1 = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP1_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP1 = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f69f7302cbd65fac
  have hBridge2 : q11EdgeS002G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP0 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14821819247942357398225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14821819247942357398225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP0 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 0 q11EdgeS002G039082P02AtanP0 q11EdgeS002G039082P02AtanP1 q11EdgeS002G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a41e44017499fb05 : q11EdgeS002G039082P02AtanP2 = N3.frac (219686325818674549055016334739139391233150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP2_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP2 = N3.frac (219686325818674549055016334739139391233150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a41e44017499fb05
  have hBridge2 : q11EdgeS002G039082P02AtanP1 = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f69f7302cbd65fac
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14821819247942357398225 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (219686325818674549055016334739139391233150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP1 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (219686325818674549055016334739139391233150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219686325818674549055016334739139391233150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (219686325818674549055016334739139391233150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP1 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 1 q11EdgeS002G039082P02AtanP1 q11EdgeS002G039082P02AtanP2 q11EdgeS002G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3aad595aecbe9e03 : q11EdgeS002G039082P02AtanP3 = N3.frac (3256151012528966497636782563301481278785026078873161572344532640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP3_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP3 = N3.frac (3256151012528966497636782563301481278785026078873161572344532640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aad595aecbe9e03
  have hBridge2 : q11EdgeS002G039082P02AtanP2 = N3.frac (219686325818674549055016334739139391233150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a41e44017499fb05
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219686325818674549055016334739139391233150625 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3256151012528966497636782563301481278785026078873161572344532640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP2 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (3256151012528966497636782563301481278785026078873161572344532640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3256151012528966497636782563301481278785026078873161572344532640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3256151012528966497636782563301481278785026078873161572344532640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP2 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 2 q11EdgeS002G039082P02AtanP2 q11EdgeS002G039082P02AtanP3 q11EdgeS002G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31a24a351e36e141 : q11EdgeS002G039082P02AtanP4 = N3.frac (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP4_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP4 = N3.frac (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31a24a351e36e141
  have hBridge2 : q11EdgeS002G039082P02AtanP3 = N3.frac (3256151012528966497636782563301481278785026078873161572344532640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aad595aecbe9e03
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3256151012528966497636782563301481278785026078873161572344532640625 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP3 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP3 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 3 q11EdgeS002G039082P02AtanP3 q11EdgeS002G039082P02AtanP4 q11EdgeS002G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f38f6a467c499d9a : q11EdgeS002G039082P02AtanP5 = N3.frac (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP5_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP5 = N3.frac (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f38f6a467c499d9a
  have hBridge2 : q11EdgeS002G039082P02AtanP4 = N3.frac (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31a24a351e36e141
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48262081751708831776085540058057080108918902575403569329492662987130003001897963937890625 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP4 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP4 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 4 q11EdgeS002G039082P02AtanP4 q11EdgeS002G039082P02AtanP5 q11EdgeS002G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8deaaa32bdd78f90 : q11EdgeS002G039082P02AtanP6 = N3.frac (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanP6_exact : (q11EdgeS002G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P02AtanP6 = N3.frac (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8deaaa32bdd78f90
  have hBridge2 : q11EdgeS002G039082P02AtanP5 = N3.frac (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f38f6a467c499d9a
  have hBridge3 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121744894135 : Int) * (121744894135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14821819247942357398225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P02AtanDown ^ 2) = (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanDown) := pow_two q11EdgeS002G039082P02AtanDown
  have hBridge10 : (q11EdgeS002G039082P02AtanDown ^ 2) = N3.frac (14821819247942357398225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (715331852253245567751132437111166102687149732014215709328852796480647105436477605713444183239294859869619140625 : Int) * (14821819247942357398225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P02AtanP5 * (q11EdgeS002G039082P02AtanDown ^ 2)) = N3.frac (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P02AtanP5 * (q11EdgeS002G039082P02AtanDown ^ 2)) = q11EdgeS002G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P02AtanDown ^ 2) 5 q11EdgeS002G039082P02AtanP5 q11EdgeS002G039082P02AtanP6 q11EdgeS002G039082P02AtanP5_exact hBridge19
def q11EdgeS002G039082P02AtanSeries : QI := ⟨((3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Rat) / (9009 * 2 ^ 520)), ((3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G039082P02AtanShifted : QI := ⟨((3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Rat) / (9009 * 2 ^ 520)), ((3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G039082P02AtanPositive : QI := ⟨((4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G039082P02AtanValue : QI := ⟨((401464461903 : Rat) / 274877906944), ((802928923807 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_96223fc0dbd50f27 : q11EdgeS002G039082P02AtanSeries.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f06a2637dfe5f24d : q11EdgeS002G039082P02AtanSeries.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanSeries_exact : atser q11EdgeS002G039082P02AtanRatio = q11EdgeS002G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P02AtanRatio q11EdgeS002G039082P02AtanDown q11EdgeS002G039082P02AtanUp q11EdgeS002G039082P02AtanH0 q11EdgeS002G039082P02AtanP6 q11EdgeS002G039082P02AtanSeries
    q11EdgeS002G039082P02AtanDown_exact q11EdgeS002G039082P02AtanUp_exact q11EdgeS002G039082P02AtanH0_exact q11EdgeS002G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02AtanDown = N3.frac (121744894135) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P02AtanUp = N3.frac (15218111767) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G039082P02AtanH0 = N3.frac (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41a5fe3407fa0000
  have hBridge7 : q11EdgeS002G039082P02AtanP6 = N3.frac (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8deaaa32bdd78f90
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121744894135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121744894135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (121744894135 : Int) * (1782239218341103819592864516668066262222046905240863672545133350156168864435998799348709523577694348446873836508287858160593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (216978524960182834835377429383151670029388250341553324489974565724220664117943840309695747896832684899052456897402803341867290613822055 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) = N3.frac (216978524960182834835377429383151670029388250341553324489974565724220664117943840309695747896832684899052456897402803341867290613822055) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121744894135 : Int) * (10602519416393413737468015859458268947155856241163270080742070135863689712588740155091500451324974016144830945805574865456035400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) = N3.frac (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat)) = N3.frac (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((216978524960182834835377429383151670029388250341553324489974565724220664117943840309695747896832684899052456897402803341867290613822055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) - ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat))) = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((216978524960182834835377429383151670029388250341553324489974565724220664117943840309695747896832684899052456897402803341867290613822055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1290802603913098138979298273758247991421847627425701345230356230931469970849604746974638203684863682077178224324571634287761898317368978271484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3410042234642304526542944445474820397738487062335346920417900772235950353572198302911389336837762222787249412086700803286303217321293854794720941735748794323715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) + ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat))) = N3.frac (3410042234642304526542944445474820397738487062335346920417900772235950353572198302911389336837762222787249412086700803286303217321293854794720941735748794323715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15218111767 : Int) * 1099511627776 - (121744894135 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G039082P02AtanUp - q11EdgeS002G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3410042234642304526542944445474820397738487062335346920417900772235950353572198302911389336837762222787249412086700803286303217321293854794720941735748794323715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) + ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P02AtanUp - q11EdgeS002G039082P02AtanDown)) = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082P02AtanSeries.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96223fc0dbd50f27
  have hBridge52 : q11EdgeS002G039082P02AtanSeries.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06a2637dfe5f24d
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) - ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat))) = q11EdgeS002G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanH0) + ((q11EdgeS002G039082P02AtanDown * q11EdgeS002G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P02AtanUp - q11EdgeS002G039082P02AtanDown)) = q11EdgeS002G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ace6bc2581f2cc08 : q11EdgeS002G039082P02AtanShifted.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01cdfae2b79f5226 : q11EdgeS002G039082P02AtanShifted.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanShifted_exact : atanS q11EdgeS002G039082P02AtanReduced = q11EdgeS002G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P02AtanReduced q11EdgeS002G039082P02AtanRatio q11EdgeS002G039082P02AtanIndex q11EdgeS002G039082P02AtanSeries q11EdgeS002G039082P02AtanShifted
    q11EdgeS002G039082P02AtanIndex_exact q11EdgeS002G039082P02AtanRatio_exact q11EdgeS002G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02AtanSeries.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96223fc0dbd50f27
  have hBridge5 : q11EdgeS002G039082P02AtanSeries.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06a2637dfe5f24d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082P02AtanSeries.lo) = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082P02AtanSeries.hi) = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082P02AtanShifted.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace6bc2581f2cc08
  have hBridge17 : q11EdgeS002G039082P02AtanShifted.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01cdfae2b79f5226
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082P02AtanSeries.lo) = q11EdgeS002G039082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082P02AtanSeries.hi) = q11EdgeS002G039082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2867ff320b061de : q11EdgeS002G039082P02AtanPositive.lo = N3.frac (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9c8c7d7c4dccf64 : q11EdgeS002G039082P02AtanPositive.hi = N3.frac (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P02AtanPositive_exact : atanP q11EdgeS002G039082P02AtanMagnitude = q11EdgeS002G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P02AtanMagnitude q11EdgeS002G039082P02AtanReduced q11EdgeS002G039082P02AtanShifted q11EdgeS002G039082P02AtanPositive
    q11EdgeS002G039082P02AtanReduced_exact q11EdgeS002G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02AtanMagnitude = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (2376133907175259615781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2113033305350259615780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P02AtanShifted.lo = N3.frac (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace6bc2581f2cc08
  have hBridge24 : q11EdgeS002G039082P02AtanShifted.hi = N3.frac (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01cdfae2b79f5226
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3410042234670428359232741219487337207181693697583836041085169497334040498621463276906416605309426060469748411254879684108775969586958945607615649898073162519299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P02AtanShifted.hi) = N3.frac (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3410042234640515474133920891454195090331058130619236239606288750171461079836127285531791784658455374236942191023341834267389361036171016803653068331864516979965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P02AtanShifted.lo) = N3.frac (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P02AtanPositive.lo = N3.frac (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2867ff320b061de
  have hBridge46 : q11EdgeS002G039082P02AtanPositive.hi = N3.frac (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c8c7d7c4dccf64
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P02AtanShifted.hi) = q11EdgeS002G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P02AtanShifted.lo) = q11EdgeS002G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P02AtanValue_exact : atanI q11EdgeS002G039082P02AtanArgument = q11EdgeS002G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P02AtanArgument q11EdgeS002G039082P02AtanMagnitude q11EdgeS002G039082P02AtanPositive q11EdgeS002G039082P02AtanValue
    q11EdgeS002G039082P02AtanMagnitude_exact q11EdgeS002G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02AtanArgument = N3.frac (2376133907175259615781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (2376133907175259615781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376133907175259615781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P02AtanPositive.lo = N3.frac (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2867ff320b061de
  have hBridge10 : q11EdgeS002G039082P02AtanPositive.hi = N3.frac (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c8c7d7c4dccf64
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1605857847612 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1772901788550118762398399811474696152592573930662273624368802084489791968249630623028431072193193796594480781059519428033267420835088241903548914801383716800112748749737951232 rfl
  have hInt13 : (4307067625985523195119278896749290361172178286268151436199408434354027930403832641912939698707703409049533736013428681234343056685719407819708141299669563753232830656634280557 : Int) * 1099511627776 < ((1605857847612 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1176095810103515448296482786397287923639398888617923444476695109028014968931340683465906953983213258582753032670999439938936405587099908698194755703885121599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P02AtanPositive.lo) = N3.frac (1605857847612) 1099511627776 := root129_rdn_cert (1605857847612 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1605857847614 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1960497546646832730487382530575972669205025481556802924710979333239115061696536816133090564223583276411731303682635998395119815433280191696264173160694802105878453218101428223 rfl
  have hInt17 : (4307067625988375910158859502574088351413831292603592117677415903885092632902118202009120730602296113313863319156504191264694959144301576058262491345916308257169855588750468499 : Int) * 1099511627776 ≤ (1605857847614 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 988500052006801480207500067296011407026947337723394144134517860278691875484434490361247461952823778765502510047882869577084010988907958905479497344574036294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G039082P02AtanPositive.hi) = N3.frac (1605857847614) 1099511627776 := root129_rup_cert (1605857847614 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P02AtanValue.lo = N3.frac (401464461903) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G039082P02AtanValue.hi = N3.frac (802928923807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605857847612 : Int) * 274877906944 = (401464461903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P02AtanPositive.lo) = q11EdgeS002G039082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605857847614 : Int) * 549755813888 = (802928923807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P02AtanPositive.hi) = q11EdgeS002G039082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P02 : EV := ⟨⟨((-410927529561 : Rat) / 1099511627776), ((-410927529557 : Rat) / 1099511627776)⟩, ⟨((1407400394689 : Rat) / 2199023255552), ((1407400394691 : Rat) / 2199023255552)⟩, ⟨((401464461903 : Rat) / 274877906944), ((802928923807 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G039082P02AtU_exact : edge q11EdgeS002G039082P02U q11EdgeS002G039082Y = q11EdgeS002G039082P02 := by
  refine q11Edge082_exact q11EdgeS002G039082P02U q11EdgeS002G039082Y q11EdgeS002G039082P02LogArgument q11EdgeS002G039082P02AtanArgument q11EdgeS002G039082P02LogValue q11EdgeS002G039082P02AtanValue q11EdgeS002G039082P02
    q11EdgeS002G039082P02LogArgument_exact q11EdgeS002G039082P02AtanArgument_exact q11EdgeS002G039082P02LogValue_exact q11EdgeS002G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P02U = N3.frac (2376133907175259615781) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (2376133907175259615781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376133907175259615781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P02LogValue.lo = N3.frac (1407400394689) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P02LogValue.hi = N3.frac (1407400394691) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1407400394689 : Int) * (2199023255552 : Int) = (1407400394689 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) = N3.frac (1407400394689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1407400394691 : Int) * (2199023255552 : Int) = (1407400394691 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) = N3.frac (1407400394691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P02AtanValue.lo = N3.frac (401464461903) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G039082P02AtanValue.hi = N3.frac (802928923807) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1407400394689 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791622860863 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-791622860863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (163058864127442309829959352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2376133907175259615781 : Int) * (-791622860863 : Int) * (163058864127442309829959352320000 : Int) = (-110647171846568064716429729534059 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (-110647171846568064716429729534059) (163058864127442309829959352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (401464461903 : Int) * (1082812769596296588714573824 : Int) = (330079817306340889915546875 : Int) * 252111994101734969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.lo) = N3.frac (330079817306340889915546875) (1082812769596296588714573824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (163058864127442309829959352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082812769596296588714573824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-110647171846568064716429729534059 : Int) * 1082812769596296588714573824 + (330079817306340889915546875 : Int) * 163058864127442309829959352320000) * (2772000690166519267109308989440000 : Int) = (-1035997589087424421995505402079003 : Int) * 163058864127442309829959352320000 * 1082812769596296588714573824 := rfl
  have hBridge57 : ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.lo)) = N3.frac (-1035997589087424421995505402079003) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1407400394691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791622860861 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-791622860861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2376133907175259615781 : Int) * (-791622860861 : Int) * (2772000690166519267109308989440000 : Int) = (-1881001921386904832364954882847441 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1881001921386904832364954882847441) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (802928923807 : Int) * (2165625539192593177429147648 : Int) = (660159634613503969211796875 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.hi) = N3.frac (660159634613503969211796875) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1881001921386904832364954882847441 : Int) * 2165625539192593177429147648 + (660159634613503969211796875 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (-1035997589081619751773854882847441 : Int) * 2772000690166519267109308989440000 * 2165625539192593177429147648 := rfl
  have hBridge77 : ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.hi)) = N3.frac (-1035997589081619751773854882847441) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-410927529561 : Int) * 2772000690166519267109308989440000 ≤ (-1035997589087424421995505402079003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1989147547882541980702673754652672 rfl
  have hInt80 : (-1035997589087424421995505402079003 : Int) * 1099511627776 < ((-410927529561 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782853142283977286406635234787327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.lo))) = N3.frac (-410927529561) 1099511627776 := root129_rdn_cert (-410927529561 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-410927529557 : Int)-1) * 2772000690166519267109308989440000 < (-1035997589081619751773854882847441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55447881492821297065074081398783 rfl
  have hInt84 : (-1035997589081619751773854882847441 : Int) * 1099511627776 ≤ (-410927529557 : Int) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2716552808673697970044234908041216 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.hi))) = N3.frac (-410927529557) 1099511627776 := root129_rup_cert (-410927529557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P02.g.lo = N3.frac (-410927529561) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-410927529561 : Int) * 1099511627776 = (-410927529561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.lo))) = q11EdgeS002G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P02.g.hi = N3.frac (-410927529557) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-410927529557 : Int) * 1099511627776 = (-410927529557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P02AtanValue.hi))) = q11EdgeS002G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P02.l.lo = N3.frac (1407400394689) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1407400394689 : Int) * 2199023255552 = (1407400394689 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.lo) = q11EdgeS002G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P02.l.hi = N3.frac (1407400394691) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1407400394691 : Int) * 2199023255552 = (1407400394691 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P02LogValue.hi) = q11EdgeS002G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P02.a.lo = N3.frac (401464461903) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401464461903 : Int) * 274877906944 = (401464461903 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G039082P02AtanValue.lo = q11EdgeS002G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P02.a.hi = N3.frac (802928923807) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (802928923807 : Int) * 549755813888 = (802928923807 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G039082P02AtanValue.hi = q11EdgeS002G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P02_exact : edge (q11EdgeS002G039082X - pinnedEdge 2) q11EdgeS002G039082Y = q11EdgeS002G039082P02 := by
  rw [q11EdgeS002G039082P02U_exact]
  exact q11EdgeS002G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
