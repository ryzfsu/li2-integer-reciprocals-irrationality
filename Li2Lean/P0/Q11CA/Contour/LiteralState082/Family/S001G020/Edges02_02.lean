/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P02U : Rat := ((9524989785498197290741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082P02LogArgument : Rat := ((91008130089859325315616100701871672484329081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082P02AtanArgument : Rat := ((9524989785498197290741 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082P02U_exact : q11EdgeS001G020082X - pinnedEdge 2 = q11EdgeS001G020082P02U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (16 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (9524989785498197290741 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 2) = N3.frac (9524989785498197290741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P02U = N3.frac (9524989785498197290741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9524989785498197290741 : Int) * 5010781627963400045000 = (9524989785498197290741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 2) = q11EdgeS001G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P02LogArgument_exact : q11EdgeS001G020082P02U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P02LogArgument := by
  have hBridge1 : q11EdgeS001G020082P02U = N3.frac (9524989785498197290741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9524989785498197290741 : Int) * (9524989785498197290741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (90725430413844994435693600701871672484329081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082P02U * q11EdgeS001G020082P02U) = N3.frac (90725430413844994435693600701871672484329081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02U ^ 2) = (q11EdgeS001G020082P02U * q11EdgeS001G020082P02U) := pow_two q11EdgeS001G020082P02U
  have hBridge8 : (q11EdgeS001G020082P02U ^ 2) = N3.frac (90725430413844994435693600701871672484329081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90725430413844994435693600701871672484329081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P02U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P02LogArgument = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 = (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P02U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P02AtanArgument_exact : q11EdgeS001G020082P02U / q11EdgeS001G020082Y = q11EdgeS001G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P02U = N3.frac (9524989785498197290741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9524989785498197290741 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (9524989785498197290741 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P02U / q11EdgeS001G020082Y) = N3.frac (9524989785498197290741) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P02AtanArgument = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9524989785498197290741 : Int) * 531695096850000000000 = (9524989785498197290741 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P02U / q11EdgeS001G020082Y) = q11EdgeS001G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P02LogK : Int := 2
def q11EdgeS001G020082P02LogDown : Rat := ((498171729013 : Rat) / 549755813888)
def q11EdgeS001G020082P02LogUp : Rat := ((996343458027 : Rat) / 1099511627776)
def q11EdgeS001G020082P02LogY : Rat := ((-51584084875 : Rat) / 1047927542901)
theorem q11EdgeS001G020082P02LogK_exact : logRed q11EdgeS001G020082P02LogArgument = q11EdgeS001G020082P02LogK := by
  have hBridge1 : q11EdgeS001G020082P02LogArgument = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11796656767679076758944390806271753102834679 : Int) * 91008130089859325315616100701871672484329081 + (42759063206383191752108696217393866883570423 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P02LogArgument.num = (91008130089859325315616100701871672484329081 : Int) ∧ q11EdgeS001G020082P02LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-11796656767679076758944390806271753102834679) (42759063206383191752108696217393866883570423) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91008130089859325315616100701871672484329081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91008130089859325315616100701871672484329081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91008130089859325315616100701871672484329081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91008130089859325315616100701871672484329081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P02LogArgument / pow2z (2 : Int)) = N3.frac (91008130089859325315616100701871672484329081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100431730092542166479208344306824008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431730092542166479208344306824008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91008130089859325315616100701871672484329081 : Int) * 3 ≤ (4 : Int) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128702530100590689969985075121681014947012757 rfl
  have hBridge42 : (q11EdgeS001G020082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100431730092542166479208344306824008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431730092542166479208344306824008099999999 rfl
  have hInt45 : (2 : Int) * 100431730092542166479208344306824008100000000 ≤ (91008130089859325315616100701871672484329081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72160930084493642988431613491967001252987243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91008130089859325315616100701871672484329081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G020082P02LogDown_exact : rdn (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK) = q11EdgeS001G020082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogArgument = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91008130089859325315616100701871672484329081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK) = N3.frac (91008130089859325315616100701871672484329081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996343458026 : Int) * 100431730092542166479208344306824008100000000 ≤ (91008130089859325315616100701871672484329081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13844785513960637453796523356783690964153856 rfl
  have hInt18 : (91008130089859325315616100701871672484329081 : Int) * 1099511627776 < ((996343458026 : Int)+1) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86586944578581529025411820950040317135846143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK)) = N3.frac (996343458026) 1099511627776 := root129_rdn_cert (996343458026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P02LogDown = N3.frac (498171729013) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996343458026 : Int) * 549755813888 = (498171729013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK)) = q11EdgeS001G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P02LogUp_exact : rup (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK) = q11EdgeS001G020082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogArgument = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100431730092542166479208344306824008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91008130089859325315616100701871672484329081 : Int) * 1 * (100431730092542166479208344306824008100000000 : Int) = (91008130089859325315616100701871672484329081 : Int) * 25107932523135541619802086076706002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK) = N3.frac (91008130089859325315616100701871672484329081) (100431730092542166479208344306824008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100431730092542166479208344306824008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996343458027 : Int)-1) * 100431730092542166479208344306824008100000000 < (91008130089859325315616100701871672484329081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13844785513960637453796523356783690964153855 rfl
  have hInt18 : (91008130089859325315616100701871672484329081 : Int) * 1099511627776 ≤ (996343458027 : Int) * 100431730092542166479208344306824008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86586944578581529025411820950040317135846144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK)) = N3.frac (996343458027) 1099511627776 := root129_rup_cert (996343458027 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P02LogUp = N3.frac (996343458027) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996343458027 : Int) * 1099511627776 = (996343458027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P02LogArgument / pow2z q11EdgeS001G020082P02LogK)) = q11EdgeS001G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P02LogY_exact : logCoordinate q11EdgeS001G020082P02LogDown = q11EdgeS001G020082P02LogY := by
  have hBridge1 : q11EdgeS001G020082P02LogDown = N3.frac (498171729013) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498171729013 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51584084875 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P02LogDown - (1 : Rat)) = N3.frac (-51584084875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498171729013 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047927542901 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P02LogDown + (1 : Rat)) = N3.frac (1047927542901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51584084875 : Int) * 549755813888 * (1047927542901 : Int) = (-51584084875 : Int) * 549755813888 * (1047927542901 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P02LogDown - (1 : Rat)) / (q11EdgeS001G020082P02LogDown + (1 : Rat))) = N3.frac (-51584084875) (1047927542901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P02LogDown = ((q11EdgeS001G020082P02LogDown - (1 : Rat)) / (q11EdgeS001G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P02LogDown = N3.frac (-51584084875) (1047927542901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt23 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51584084875 : Int) * 1047927542901 = (-51584084875 : Int) * 1047927542901 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P02LogDown = q11EdgeS001G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P02LogH0 : Rat := ((41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484 : Rat) / 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359)
def q11EdgeS001G020082P02LogH1 : Rat := ((12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053 : Rat) / 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159)
def q11EdgeS001G020082P02LogH2 : Rat := ((34049397787873273601158764213900358256133829398412500870507232015840055584 : Rat) / 169952284111083666374156352096878865770532748777287200511758424838763949795)
def q11EdgeS001G020082P02LogH3 : Rat := ((4430122973514442570869636025748101107156673045037 : Rat) / 30952411540809421037955888712864283743463354877759)
def q11EdgeS001G020082P02LogH4 : Rat := ((448282286932863703123868 : Rat) / 4026557828958599716817937)
def q11EdgeS001G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P02LogP1 : Rat := ((2660917812391203765625 : Rat) / 1098152135170527195495801)
def q11EdgeS001G020082P02LogP2 : Rat := ((7080483604300789480299112011239179931640625 : Rat) / 1205938111979587832647632027773933132862208631601)
def q11EdgeS001G020082P02LogP3 : Rat := ((18840584943027842382238671528342877442515915957107242584228515625 : Rat) / 1324303512553898699019400146209445707302852587874965198792922790951407401)
def q11EdgeS001G020082P02LogP4 : Rat := ((50133248070772298783117561534135564349508814435421785582994946785793364048004150390625 : Rat) / 1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201)
def q11EdgeS001G020082P02LogP5 : Rat := ((133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625 : Rat) / 1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001)
def q11EdgeS001G020082P02LogP6 : Rat := ((354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625 : Rat) / 1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801)
theorem q11EdgeS001G020082P02LogH6_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 6 0 = q11EdgeS001G020082P02LogH6 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P02LogH5_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 5 1 = q11EdgeS001G020082P02LogH5 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098152135170527195495801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH6)) = q11EdgeS001G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 5 0 q11EdgeS001G020082P02LogH6 q11EdgeS001G020082P02LogH5 q11EdgeS001G020082P02LogH6_exact hBridge32
theorem q11EdgeS001G020082P02LogH4_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 4 2 = q11EdgeS001G020082P02LogH4 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH4 = N3.frac (448282286932863703123868) (4026557828958599716817937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12079673486875799150453811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (1 : Int) * (12079673486875799150453811 : Int) = (2660917812391203765625 : Int) * 1098152135170527195495801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH5) = N3.frac (2660917812391203765625) (12079673486875799150453811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12079673486875799150453811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4026557828958599716817937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12079673486875799150453811 + (2660917812391203765625 : Int) * 9) * (4026557828958599716817937 : Int) = (448282286932863703123868 : Int) * 9 * 12079673486875799150453811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH5)) = N3.frac (448282286932863703123868) (4026557828958599716817937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4026557828958599716817937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4026557828958599716817937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448282286932863703123868 : Int) * 4026557828958599716817937 = (448282286932863703123868 : Int) * 4026557828958599716817937 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH5)) = q11EdgeS001G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 4 1 q11EdgeS001G020082P02LogH5 q11EdgeS001G020082P02LogH4 q11EdgeS001G020082P02LogH5_exact hBridge32
theorem q11EdgeS001G020082P02LogH3_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 3 3 = q11EdgeS001G020082P02LogH3 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH3 = N3.frac (4430122973514442570869636025748101107156673045037) (30952411540809421037955888712864283743463354877759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH4 = N3.frac (448282286932863703123868) (4026557828958599716817937) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4026557828958599716817937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4421773077258488719707984101837754820494764982537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (448282286932863703123868 : Int) * (4421773077258488719707984101837754820494764982537 : Int) = (1192842322279121594521703415763755237415437500 : Int) * 1098152135170527195495801 * 4026557828958599716817937 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH4) = N3.frac (1192842322279121594521703415763755237415437500) (4421773077258488719707984101837754820494764982537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4421773077258488719707984101837754820494764982537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30952411540809421037955888712864283743463354877759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4421773077258488719707984101837754820494764982537 + (1192842322279121594521703415763755237415437500 : Int) * 7) * (30952411540809421037955888712864283743463354877759 : Int) = (4430122973514442570869636025748101107156673045037 : Int) * 7 * 4421773077258488719707984101837754820494764982537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH4)) = N3.frac (4430122973514442570869636025748101107156673045037) (30952411540809421037955888712864283743463354877759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30952411540809421037955888712864283743463354877759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30952411540809421037955888712864283743463354877759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4430122973514442570869636025748101107156673045037 : Int) * 30952411540809421037955888712864283743463354877759 = (4430122973514442570869636025748101107156673045037 : Int) * 30952411540809421037955888712864283743463354877759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH4)) = q11EdgeS001G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 3 2 q11EdgeS001G020082P02LogH4 q11EdgeS001G020082P02LogH3 q11EdgeS001G020082P02LogH4_exact hBridge32
theorem q11EdgeS001G020082P02LogH2_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 2 4 = q11EdgeS001G020082P02LogH2 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH2 = N3.frac (34049397787873273601158764213900358256133829398412500870507232015840055584) (169952284111083666374156352096878865770532748777287200511758424838763949795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH3 = N3.frac (4430122973514442570869636025748101107156673045037) (30952411540809421037955888712864283743463354877759) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30952411540809421037955888712864283743463354877759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33990456822216733274831270419375773154106549755457440102351684967752789959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (4430122973514442570869636025748101107156673045037 : Int) * (33990456822216733274831270419375773154106549755457440102351684967752789959 : Int) = (11788193131308065265498758904917020405455928591012153631109409617453125 : Int) * 1098152135170527195495801 * 30952411540809421037955888712864283743463354877759 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH3) = N3.frac (11788193131308065265498758904917020405455928591012153631109409617453125) (33990456822216733274831270419375773154106549755457440102351684967752789959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33990456822216733274831270419375773154106549755457440102351684967752789959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169952284111083666374156352096878865770532748777287200511758424838763949795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33990456822216733274831270419375773154106549755457440102351684967752789959 + (11788193131308065265498758904917020405455928591012153631109409617453125 : Int) * 5) * (169952284111083666374156352096878865770532748777287200511758424838763949795 : Int) = (34049397787873273601158764213900358256133829398412500870507232015840055584 : Int) * 5 * 33990456822216733274831270419375773154106549755457440102351684967752789959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH3)) = N3.frac (34049397787873273601158764213900358256133829398412500870507232015840055584) (169952284111083666374156352096878865770532748777287200511758424838763949795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169952284111083666374156352096878865770532748777287200511758424838763949795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169952284111083666374156352096878865770532748777287200511758424838763949795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34049397787873273601158764213900358256133829398412500870507232015840055584 : Int) * 169952284111083666374156352096878865770532748777287200511758424838763949795 = (34049397787873273601158764213900358256133829398412500870507232015840055584 : Int) * 169952284111083666374156352096878865770532748777287200511758424838763949795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH3)) = q11EdgeS001G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 2 3 q11EdgeS001G020082P02LogH3 q11EdgeS001G020082P02LogH2 q11EdgeS001G020082P02LogH3_exact hBridge32
theorem q11EdgeS001G020082P02LogH1_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 1 5 = q11EdgeS001G020082P02LogH1 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH1 = N3.frac (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053) (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH2 = N3.frac (34049397787873273601158764213900358256133829398412500870507232015840055584) (169952284111083666374156352096878865770532748777287200511758424838763949795) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169952284111083666374156352096878865770532748777287200511758424838763949795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (34049397787873273601158764213900358256133829398412500870507232015840055584 : Int) * (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) = (18120529814989128791190461825948970840175415604068236080881699576676297942985570320034021700000 : Int) * 1098152135170527195495801 * 169952284111083666374156352096878865770532748777287200511758424838763949795 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH2) = N3.frac (18120529814989128791190461825948970840175415604068236080881699576676297942985570320034021700000) (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 + (18120529814989128791190461825948970840175415604068236080881699576676297942985570320034021700000 : Int) * 3) * (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) = (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053 : Int) * 3 * 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH2)) = N3.frac (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053) (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053 : Int) * 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 = (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053 : Int) * 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH2)) = q11EdgeS001G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 1 4 q11EdgeS001G020082P02LogH2 q11EdgeS001G020082P02LogH1 q11EdgeS001G020082P02LogH2_exact hBridge32
theorem q11EdgeS001G020082P02LogH0_exact : hsum (q11EdgeS001G020082P02LogY ^ 2) 0 6 = q11EdgeS001G020082P02LogH0 := by
  have hBridge1 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt2 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge6 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge8 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P02LogH0 = N3.frac (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484) (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P02LogH1 = N3.frac (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053) (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159) := rfl
  have hInt19 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2660917812391203765625 : Int) * (12460351441394628580122936150536572262091853610124846941593347048251753780257328553263112694854053 : Int) * (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) = (33155971099061377714857865154893818137146694584487966342576551571318796896848624142761003003839833435727683093393328125 : Int) * 1098152135170527195495801 * 37326692734738918353995237066131869873755034583562336116537396046025232446943028948829236019462159 := rfl
  have hBridge23 : ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH1) = N3.frac (33155971099061377714857865154893818137146694584487966342576551571318796896848624142761003003839833435727683093393328125) (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 + (33155971099061377714857865154893818137146694584487966342576551571318796896848624142761003003839833435727683093393328125 : Int) * 1) * (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) = (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484 : Int) * 1 * 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH1)) = N3.frac (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484) (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484 : Int) * 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 = (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484 : Int) * 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P02LogY ^ 2) * q11EdgeS001G020082P02LogH1)) = q11EdgeS001G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 0 5 q11EdgeS001G020082P02LogH1 q11EdgeS001G020082P02LogH0 q11EdgeS001G020082P02LogH1_exact hBridge32
theorem q11EdgeS001G020082P02LogP0_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P02LogP0 := by
  have hBridge1 : q11EdgeS001G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P02LogP1_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P02LogP1 := by
  have hBridge1 : q11EdgeS001G020082P02LogP1 = N3.frac (2660917812391203765625) (1098152135170527195495801) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2660917812391203765625 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP0 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2660917812391203765625 : Int) * 1098152135170527195495801 = (2660917812391203765625 : Int) * 1098152135170527195495801 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP0 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 0 q11EdgeS001G020082P02LogP0 q11EdgeS001G020082P02LogP1 q11EdgeS001G020082P02LogP0_exact hBridge19
theorem q11EdgeS001G020082P02LogP2_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P02LogP2 := by
  have hBridge1 : q11EdgeS001G020082P02LogP2 = N3.frac (7080483604300789480299112011239179931640625) (1205938111979587832647632027773933132862208631601) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP1 = N3.frac (2660917812391203765625) (1098152135170527195495801) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1205938111979587832647632027773933132862208631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2660917812391203765625 : Int) * (2660917812391203765625 : Int) * (1205938111979587832647632027773933132862208631601 : Int) = (7080483604300789480299112011239179931640625 : Int) * 1098152135170527195495801 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP1 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (7080483604300789480299112011239179931640625) (1205938111979587832647632027773933132862208631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1205938111979587832647632027773933132862208631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1205938111979587832647632027773933132862208631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7080483604300789480299112011239179931640625 : Int) * 1205938111979587832647632027773933132862208631601 = (7080483604300789480299112011239179931640625 : Int) * 1205938111979587832647632027773933132862208631601 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP1 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 1 q11EdgeS001G020082P02LogP1 q11EdgeS001G020082P02LogP2 q11EdgeS001G020082P02LogP1_exact hBridge19
theorem q11EdgeS001G020082P02LogP3_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P02LogP3 := by
  have hBridge1 : q11EdgeS001G020082P02LogP3 = N3.frac (18840584943027842382238671528342877442515915957107242584228515625) (1324303512553898699019400146209445707302852587874965198792922790951407401) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP2 = N3.frac (7080483604300789480299112011239179931640625) (1205938111979587832647632027773933132862208631601) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1205938111979587832647632027773933132862208631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1324303512553898699019400146209445707302852587874965198792922790951407401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7080483604300789480299112011239179931640625 : Int) * (2660917812391203765625 : Int) * (1324303512553898699019400146209445707302852587874965198792922790951407401 : Int) = (18840584943027842382238671528342877442515915957107242584228515625 : Int) * 1205938111979587832647632027773933132862208631601 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP2 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (18840584943027842382238671528342877442515915957107242584228515625) (1324303512553898699019400146209445707302852587874965198792922790951407401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1324303512553898699019400146209445707302852587874965198792922790951407401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1324303512553898699019400146209445707302852587874965198792922790951407401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18840584943027842382238671528342877442515915957107242584228515625 : Int) * 1324303512553898699019400146209445707302852587874965198792922790951407401 = (18840584943027842382238671528342877442515915957107242584228515625 : Int) * 1324303512553898699019400146209445707302852587874965198792922790951407401 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP2 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 2 q11EdgeS001G020082P02LogP2 q11EdgeS001G020082P02LogP3 q11EdgeS001G020082P02LogP2_exact hBridge19
theorem q11EdgeS001G020082P02LogP4_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P02LogP4 := by
  have hBridge1 : q11EdgeS001G020082P02LogP4 = N3.frac (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625) (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP3 = N3.frac (18840584943027842382238671528342877442515915957107242584228515625) (1324303512553898699019400146209445707302852587874965198792922790951407401) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1324303512553898699019400146209445707302852587874965198792922790951407401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18840584943027842382238671528342877442515915957107242584228515625 : Int) * (2660917812391203765625 : Int) * (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 : Int) = (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625 : Int) * 1324303512553898699019400146209445707302852587874965198792922790951407401 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP3 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625) (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625 : Int) * 1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 = (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625 : Int) * 1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP3 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 3 q11EdgeS001G020082P02LogP3 q11EdgeS001G020082P02LogP4 q11EdgeS001G020082P02LogP3_exact hBridge19
theorem q11EdgeS001G020082P02LogP5_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P02LogP5 := by
  have hBridge1 : q11EdgeS001G020082P02LogP5 = N3.frac (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625) (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP4 = N3.frac (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625) (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50133248070772298783117561534135564349508814435421785582994946785793364048004150390625 : Int) * (2660917812391203765625 : Int) * (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 : Int) = (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625 : Int) * 1454286729924892922882931314264878047029416931827104004540418027767216848582195933071268935823201 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP4 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625) (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625 : Int) * 1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 = (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625 : Int) * 1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP4 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 4 q11EdgeS001G020082P02LogP4 q11EdgeS001G020082P02LogP5 q11EdgeS001G020082P02LogP4_exact hBridge19
theorem q11EdgeS001G020082P02LogP6_exact : (q11EdgeS001G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P02LogP6 := by
  have hBridge1 : q11EdgeS001G020082P02LogP6 = N3.frac (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625) (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801) := rfl
  have hBridge2 : q11EdgeS001G020082P02LogP5 = N3.frac (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625) (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001) := rfl
  have hBridge3 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hInt4 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge8 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge10 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge9.trans hBridge8
  have hInt11 : (1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133400452784544961856481834162080564449501682534978904816902419113538670094683521093056537210941314697265625 : Int) * (2660917812391203765625 : Int) * (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 : Int) = (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625 : Int) * 1597028077617184990411132743616401209317517980411929065918323966069413208236229587621006569184378713213368692101273879001 * 1098152135170527195495801 := rfl
  have hBridge15 : (q11EdgeS001G020082P02LogP5 * (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625) (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625 : Int) * 1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 = (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625 : Int) * 1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 := rfl
  have hBridge19 : (q11EdgeS001G020082P02LogP5 * (q11EdgeS001G020082P02LogY ^ 2)) = q11EdgeS001G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02LogY ^ 2) 5 q11EdgeS001G020082P02LogP5 q11EdgeS001G020082P02LogP6 q11EdgeS001G020082P02LogP5_exact hBridge19
def q11EdgeS001G020082P02LogPositive : QI := ⟨((1415912603641 : Rat) / 1099511627776), ((353978150911 : Rat) / 274877906944)⟩
theorem q11EdgeS001G020082P02LogPositive_exact : logPos q11EdgeS001G020082P02LogArgument q11EdgeS001G020082P02LogK = q11EdgeS001G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P02LogArgument q11EdgeS001G020082P02LogK q11EdgeS001G020082P02LogDown q11EdgeS001G020082P02LogUp q11EdgeS001G020082P02LogY q11EdgeS001G020082P02LogH0 q11EdgeS001G020082P02LogP6 q11EdgeS001G020082P02LogPositive
    q11EdgeS001G020082P02LogDown_exact q11EdgeS001G020082P02LogUp_exact q11EdgeS001G020082P02LogY_exact q11EdgeS001G020082P02LogH0_exact q11EdgeS001G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02LogDown = N3.frac (498171729013) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P02LogUp = N3.frac (996343458027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P02LogY = N3.frac (-51584084875) (1047927542901) := rfl
  have hBridge7 : q11EdgeS001G020082P02LogH0 = N3.frac (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484) (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359) := rfl
  have hBridge8 : q11EdgeS001G020082P02LogP6 = N3.frac (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625) (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498171729013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498171729012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047927542901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047927542900 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51584084875 : Int) * 1 < (0 : Int) * 1047927542901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51584084874 rfl
  have hBridge16 : q11EdgeS001G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P02LogY) = N3.frac (51584084875) (1047927542901) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51584084875) (1047927542901))
  have hInt18 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51584084875 : Int) * (41023543296606809464933931617975858190620108191824000658246225014019591141626741373081929612069560139245524113692756222484 : Int) * (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) = (-2116161939285402958942105264849112744605911589848732031017029139771534654362471972558732297437772014626757934344586286653299039329500 : Int) * 1047927542901 * 40990387325507748087219073752820964372482961497239512691903648462448272344729892748939168609065720305809796430599362894359 := rfl
  have hBridge22 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0) = N3.frac (-2116161939285402958942105264849112744605911589848732031017029139771534654362471972558732297437772014626757934344586286653299039329500) (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2116161939285402958942105264849112744605911589848732031017029139771534654362471972558732297437772014626757934344586286653299039329500 : Int) * (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) = (-4232323878570805917884210529698225489211823179697464062034058279543069308724943945117464594875544029253515868689172573306598078659000 : Int) * 1 * 42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) = N3.frac (-4232323878570805917884210529698225489211823179697464062034058279543069308724943945117464594875544029253515868689172573306598078659000) (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1837834149647886774285813220466342674939281932587145611338144282461758761036228381596955168067661229572085466050780798436501601999564570184468993765564037701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51584084875 : Int) * (354967640995447446784167106056687953261305684978565244234005289029414975111123409939486618131872378962594666518270969390869140625 : Int) * (1837834149647886774285813220466342674939281932587145611338144282461758761036228381596955168067661229572085466050780798436501601999564570184468993765564037701 : Int) = (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 1047927542901 * 1753779793362594129114048908292348908001003342727527624749309139317030400668278256393834201808598531655481757563340896399430118560313622677574801 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) = N3.frac (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875) (1837834149647886774285813220466342674939281932587145611338144282461758761036228381596955168067661229572085466050780798436501601999564570184468993765564037701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047927542901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51584084875 : Int) * (-51584084875 : Int) * (1098152135170527195495801 : Int) = (2660917812391203765625 : Int) * 1047927542901 * 1047927542901 := rfl
  have hBridge37 : (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) = N3.frac (2660917812391203765625) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P02LogY ^ 2) = (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogY) := pow_two q11EdgeS001G020082P02LogY
  have hBridge39 : (q11EdgeS001G020082P02LogY ^ 2) = N3.frac (2660917812391203765625) (1098152135170527195495801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098152135170527195495801 - (2660917812391203765625 : Int) * 1) * (1098152135170527195495801 : Int) = (1095491217358135991730176 : Int) * 1 * 1098152135170527195495801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2)) = N3.frac (1095491217358135991730176) (1098152135170527195495801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1837834149647886774285813220466342674939281932587145611338144282461758761036228381596955168067661229572085466050780798436501601999564570184468993765564037701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098152135170527195495801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1833380918198075400003175429565351593354711802277483532898979471088794844469026181349606857737543909291765119613450308273513986854507538048866001035330584576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1095491217358135991730176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 1098152135170527195495801 * (1833380918198075400003175429565351593354711802277483532898979471088794844469026181349606857737543909291765119613450308273513986854507538048866001035330584576 : Int) = (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 1837834149647886774285813220466342674939281932587145611338144282461758761036228381596955168067661229572085466050780798436501601999564570184468993765564037701 * (1095491217358135991730176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))) = N3.frac (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875) (1833380918198075400003175429565351593354711802277483532898979471088794844469026181349606857737543909291765119613450308273513986854507538048866001035330584576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1833380918198075400003175429565351593354711802277483532898979471088794844469026181349606857737543909291765119613450308273513986854507538048866001035330584576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * (916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 : Int) = (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 1 * 1833380918198075400003175429565351593354711802277483532898979471088794844469026181349606857737543909291765119613450308273513986854507538048866001035330584576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2)))) = N3.frac (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875) (916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G020082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G020082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996343458027 : Int) * 549755813888 - (498171729013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996343458026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498171729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (996343458026 : Int) = (1 : Int) * 1099511627776 * (498171729013 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) / q11EdgeS001G020082P02LogDown) = N3.frac (1) (996343458026) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4232323878570805917884210529698225489211823179697464062034058279543069308724943945117464594875544029253515868689172573306598078659000 : Int) * 916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 - (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459) * (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) = (-993530065283451609680855077941617881636070734446394265630603845699212898123678721074528371888711989019846848152220413398147450501880419370247830505397583625 : Int) * 42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 * 916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) = N3.frac (-993530065283451609680855077941617881636070734446394265630603845699212898123678721074528371888711989019846848152220413398147450501880419370247830505397583625) (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-993530065283451609680855077941617881636070734446394265630603845699212898123678721074528371888711989019846848152220413398147450501880419370247830505397583625 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) * (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Int) = (6191873975978825085339804753316607581627386241448351182327656324161733859399230436852875666250419804109687430420148984862992408884669934547699681262267374839954731131653731 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogK : Rat) * L2.lo)) = N3.frac (6191873975978825085339804753316607581627386241448351182327656324161733859399230436852875666250419804109687430420148984862992408884669934547699681262267374839954731131653731) (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4232323878570805917884210529698225489211823179697464062034058279543069308724943945117464594875544029253515868689172573306598078659000 : Int) * 916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 + (18310680920987690583516521805011317942421225507254322114292033190492248447728202534917896323641218739074647727900810423307120800018310546875 : Int) * 42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459) * (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) = (-993530065283451206845874816212425044272591024197399532363642686104126383698948530245062521868256220826127728045408153755897436684051106613590230102565552375 : Int) * 42954955872579627335277166599894774212217331178289990629517194569490684605025266544921079434815990113294962288572990528621658503395459 * 916690459099037700001587714782675796677355901138741766449489735544397422234513090674803428868771954645882559806725154136756993427253769024433000517665292288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) = N3.frac (-993530065283451206845874816212425044272591024197399532363642686104126383698948530245062521868256220826127728045408153755897436684051106613590230102565552375) (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996343458026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-993530065283451206845874816212425044272591024197399532363642686104126383698948530245062521868256220826127728045408153755897436684051106613590230102565552375 : Int) * 996343458026 + (1 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) * (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) = (-993530065273330605391766328391942316539082000803601446820045521032148904223073899492775388772167409795807115036157710903455417456841171515293701570821980407 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 * 996343458026 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) / q11EdgeS001G020082P02LogDown)) = N3.frac (-993530065273330605391766328391942316539082000803601446820045521032148904223073899492775388772167409795807115036157710903455417456841171515293701570821980407) (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-993530065273330605391766328391942316539082000803601446820045521032148904223073899492775388772167409795807115036157710903455417456841171515293701570821980407 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168) * (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Int) = (6191873975983651156272791937674181278954534518429710514573225626955292129263548138079934900109340791820108710590196594905994274920506727134008533834696643742035994679259549 : Int) * 10083595050089414700017464862609433763450914912526159430944387090988371644579643997422837717556491501104708157873976695504326927699791459268763005694318215168 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) / q11EdgeS001G020082P02LogDown)) + ((q11EdgeS001G020082P02LogK : Rat) * L2.hi)) = N3.frac (6191873975983651156272791937674181278954534518429710514573225626955292129263548138079934900109340791820108710590196594905994274920506727134008533834696643742035994679259549) (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415912603641 : Int) * 4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 ≤ (6191873975978825085339804753316607581627386241448351182327656324161733859399230436852875666250419804109687430420148984862992408884669934547699681262267374839954731131653731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468344460476750790364068527220797652777290974569788447449674840220280172636970386264579046679355921718692725131762538084313365887111771194356042228429908717016330593632256 rfl
  have hInt115 : (6191873975978825085339804753316607581627386241448351182327656324161733859399230436852875666250419804109687430420148984862992408884669934547699681262267374839954731131653731 : Int) * 1099511627776 < ((1415912603641 : Int)+1) * 4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339888347678983605625094329171792757193428798019971107863620090709081001269186152423526401832002101497892509450173676126352779294444672625053807746354091282983669406367743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogK : Rat) * L2.lo))) = N3.frac (1415912603641) 1099511627776 := root129_rdn_cert (1415912603641 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415912603644 : Int)-1) * 4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 < (6191873975983651156272791937674181278954534518429710514573225626955292129263548138079934900109340791820108710590196594905994274920506727134008533834696643742035994679259549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158199951456460085528603596491159252723962435884578815185762363983800160598988106682037286111632953764320053767357192131381242367334346946046731431848346175941747381633023 rfl
  have hInt119 : (6191873975983651156272791937674181278954534518429710514573225626955292129263548138079934900109340791820108710590196594905994274920506727134008533834696643742035994679259549 : Int) * 1099511627776 ≤ (1415912603644 : Int) * 4808232808155734395989162856392590409970719772589759555313294930929361173906156538688105448511358023216585234581936214210666145181556443819409849974784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4650032856699274310460559259901431157246757336705180740127532566945561013307168432006068162399725069452265180814579022079284902814222096873363118542935653824058252618366976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) / q11EdgeS001G020082P02LogDown)) + ((q11EdgeS001G020082P02LogK : Rat) * L2.hi))) = N3.frac (1415912603644) 1099511627776 := root129_rup_cert (1415912603644 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P02LogPositive.lo = N3.frac (1415912603641) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082P02LogPositive.hi = N3.frac (353978150911) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415912603641 : Int) * 1099511627776 = (1415912603641 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogK : Rat) * L2.lo))) = q11EdgeS001G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415912603644 : Int) * 274877906944 = (353978150911 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P02LogY * q11EdgeS001G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P02LogY) * q11EdgeS001G020082P02LogP6) / ((1 : Rat) - (q11EdgeS001G020082P02LogY ^ 2))))) + ((q11EdgeS001G020082P02LogUp - q11EdgeS001G020082P02LogDown) / q11EdgeS001G020082P02LogDown)) + ((q11EdgeS001G020082P02LogK : Rat) * L2.hi))) = q11EdgeS001G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P02LogValue : QI := ⟨((1415912603641 : Rat) / 1099511627776), ((353978150911 : Rat) / 274877906944)⟩
theorem q11EdgeS001G020082P02LogValue_exact : logI q11EdgeS001G020082P02LogArgument = q11EdgeS001G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P02LogArgument q11EdgeS001G020082P02LogK q11EdgeS001G020082P02LogPositive q11EdgeS001G020082P02LogValue q11EdgeS001G020082P02LogK_exact q11EdgeS001G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02LogArgument = N3.frac (91008130089859325315616100701871672484329081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (91008130089859325315616100701871672484329081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91008130089859325315616100701871672484329080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P02LogPositive.lo = N3.frac (1415912603641) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082P02LogPositive.hi = N3.frac (353978150911) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G020082P02LogValue.lo = N3.frac (1415912603641) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082P02LogValue.hi = N3.frac (353978150911) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415912603641 : Int) * 1099511627776 = (1415912603641 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082P02LogPositive.lo = q11EdgeS001G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (353978150911 : Int) * 274877906944 = (353978150911 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G020082P02LogPositive.hi = q11EdgeS001G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P02AtanMagnitude : Rat := ((9524989785498197290741 : Rat) / 531695096850000000000)
def q11EdgeS001G020082P02AtanReduced : Rat := ((531695096850000000000 : Rat) / 9524989785498197290741)
def q11EdgeS001G020082P02AtanRatio : Rat := ((531695096850000000000 : Rat) / 9524989785498197290741)
def q11EdgeS001G020082P02AtanDown : Rat := ((30687956343 : Rat) / 549755813888)
def q11EdgeS001G020082P02AtanUp : Rat := ((61375912687 : Rat) / 1099511627776)
def q11EdgeS001G020082P02AtanIndex : Nat := 0
theorem q11EdgeS001G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P02AtanArgument = q11EdgeS001G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P02AtanArgument = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (9524989785498197290741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9524989785498197290741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P02AtanMagnitude = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9524989785498197290741 : Int) * 531695096850000000000 = (9524989785498197290741 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P02AtanArgument = q11EdgeS001G020082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P02AtanMagnitude = q11EdgeS001G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P02AtanMagnitude = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (9524989785498197290741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8993294688648197290740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (9524989785498197290741 : Int) = (531695096850000000000 : Int) * 1 * (9524989785498197290741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P02AtanMagnitude) = N3.frac (531695096850000000000) (9524989785498197290741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P02AtanReduced = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hInt14 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 9524989785498197290741 = (531695096850000000000 : Int) * 9524989785498197290741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P02AtanMagnitude) = q11EdgeS001G020082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P02AtanIndex_exact : atIdx q11EdgeS001G020082P02AtanReduced = q11EdgeS001G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P02AtanReduced = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9524989785498197290741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9524989785498197290740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 9524989785498197290741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5271429010698197290740 rfl
  have hBridge13 : q11EdgeS001G020082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P02AtanIndex]
theorem q11EdgeS001G020082P02AtanRatio_exact : (q11EdgeS001G020082P02AtanReduced - (q11EdgeS001G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P02AtanReduced * ((q11EdgeS001G020082P02AtanIndex : Rat) / 4)) = q11EdgeS001G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P02AtanReduced = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 9524989785498197290741) * (9524989785498197290741 : Int) = (531695096850000000000 : Int) * 9524989785498197290741 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P02AtanReduced - ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (9524989785498197290741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9524989785498197290741 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P02AtanReduced * ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P02AtanReduced * ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (9524989785498197290741 : Int) = (531695096850000000000 : Int) * 9524989785498197290741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P02AtanReduced - ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P02AtanReduced * ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (9524989785498197290741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P02AtanRatio = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hInt35 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9524989785498197290741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 9524989785498197290741 = (531695096850000000000 : Int) * 9524989785498197290741 := rfl
  have hBridge38 : ((q11EdgeS001G020082P02AtanReduced - ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P02AtanReduced * ((q11EdgeS001G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P02AtanDown_exact : rdn q11EdgeS001G020082P02AtanRatio = q11EdgeS001G020082P02AtanDown := by
  have hBridge1 : q11EdgeS001G020082P02AtanRatio = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hInt2 : 0 < (9524989785498197290741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61375912686 : Int) * 9524989785498197290741 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8282244178678627759674 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((61375912686 : Int)+1) * 9524989785498197290741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1242745606819569531066 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P02AtanRatio) = N3.frac (61375912686) 1099511627776 := root129_rdn_cert (61375912686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61375912686 : Int) * 549755813888 = (30687956343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P02AtanRatio) = q11EdgeS001G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P02AtanUp_exact : rup q11EdgeS001G020082P02AtanRatio = q11EdgeS001G020082P02AtanUp := by
  have hBridge1 : q11EdgeS001G020082P02AtanRatio = N3.frac (531695096850000000000) (9524989785498197290741) := rfl
  have hInt2 : 0 < (9524989785498197290741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61375912687 : Int)-1) * 9524989785498197290741 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8282244178678627759673 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (61375912687 : Int) * 9524989785498197290741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1242745606819569531067 rfl
  have hBridge5 : (rup q11EdgeS001G020082P02AtanRatio) = N3.frac (61375912687) 1099511627776 := root129_rup_cert (61375912687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P02AtanUp = N3.frac (61375912687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61375912687 : Int) * 1099511627776 = (61375912687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P02AtanRatio) = q11EdgeS001G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P02AtanH0 : Rat := ((88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023 : Rat) / (35 * 2 ^ 390))
def q11EdgeS001G020082P02AtanH1 : Rat := ((291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899 : Rat) / (105 * 2 ^ 312))
def q11EdgeS001G020082P02AtanH2 : Rat := ((192819821790802641422551912600813302123795100042438926705376530843771463 : Rat) / (35 * 2 ^ 234))
def q11EdgeS001G020082P02AtanH3 : Rat := ((91123040418867877814233559264397978723405998485 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G020082P02AtanH4 : Rat := ((301460931632694669549013 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P02AtanP1 : Rat := ((941750664509873933649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082P02AtanP2 : Rat := ((886894314104789127400446814086704854455201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082P02AtanP3 : Rat := ((835233309658214018972891997440150876993806889497001356716958449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082P02AtanP4 : Rat := ((786581524391404358531936522167174350101542528176465108256409624145325588698515950401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082P02AtanP5 : Rat := ((740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082P02AtanP6 : Rat := ((697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082P02AtanH6_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 6 0 = q11EdgeS001G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P02AtanH5_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 5 1 = q11EdgeS001G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-941750664509873933649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH6)) = q11EdgeS001G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 5 0 q11EdgeS001G020082P02AtanH6 q11EdgeS001G020082P02AtanH5 q11EdgeS001G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_944a5de9882d54c7 : q11EdgeS001G020082P02AtanH4 = N3.frac (301460931632694669549013) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanH4_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 4 2 = q11EdgeS001G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH4 = N3.frac (301460931632694669549013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_944a5de9882d54c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-941750664509873933649 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-85613696773624903059 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH5) = N3.frac (-85613696773624903059) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-85613696773624903059 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301460931632694669549013 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH5)) = N3.frac (301460931632694669549013) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301460931632694669549013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301460931632694669549013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH5)) = q11EdgeS001G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 4 1 q11EdgeS001G020082P02AtanH5 q11EdgeS001G020082P02AtanH4 q11EdgeS001G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9e244f32291943fd : q11EdgeS001G020082P02AtanH3 = N3.frac (91123040418867877814233559264397978723405998485) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanH3_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 3 3 = q11EdgeS001G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH3 = N3.frac (91123040418867877814233559264397978723405998485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e244f32291943fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH4 = N3.frac (301460931632694669549013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_944a5de9882d54c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-941750664509873933649 : Int) * (301460931632694669549013 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-31544559187650653356677540052815715012826493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH4) = N3.frac (-31544559187650653356677540052815715012826493) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-31544559187650653356677540052815715012826493 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91123040418867877814233559264397978723405998485 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH4)) = N3.frac (91123040418867877814233559264397978723405998485) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91123040418867877814233559264397978723405998485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91123040418867877814233559264397978723405998485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH4)) = q11EdgeS001G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 3 2 q11EdgeS001G020082P02AtanH4 q11EdgeS001G020082P02AtanH3 q11EdgeS001G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13b53b801fa982f0 : q11EdgeS001G020082P02AtanH2 = N3.frac (192819821790802641422551912600813302123795100042438926705376530843771463) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanH2_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 2 4 = q11EdgeS001G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH2 = N3.frac (192819821790802641422551912600813302123795100042438926705376530843771463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13b53b801fa982f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH3 = N3.frac (91123040418867877814233559264397978723405998485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e244f32291943fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-941750664509873933649 : Int) * (91123040418867877814233559264397978723405998485 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-85815183866628925124250308588682108967190235666379367834829484521765 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH3) = N3.frac (-85815183866628925124250308588682108967190235666379367834829484521765) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-85815183866628925124250308588682108967190235666379367834829484521765 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192819821790802641422551912600813302123795100042438926705376530843771463 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH3)) = N3.frac (192819821790802641422551912600813302123795100042438926705376530843771463) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192819821790802641422551912600813302123795100042438926705376530843771463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192819821790802641422551912600813302123795100042438926705376530843771463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH3)) = q11EdgeS001G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 2 3 q11EdgeS001G020082P02AtanH3 q11EdgeS001G020082P02AtanH2 q11EdgeS001G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f5de882fafaa41f : q11EdgeS001G020082P02AtanH1 = N3.frac (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanH1_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 1 5 = q11EdgeS001G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH1 = N3.frac (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f5de882fafaa41f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH2 = N3.frac (192819821790802641422551912600813302123795100042438926705376530843771463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13b53b801fa982f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-941750664509873933649 : Int) * (192819821790802641422551912600813302123795100042438926705376530843771463 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-181588195302163857674617878617422067072801774295417781027345502691250183003500364910581658487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH2) = N3.frac (-181588195302163857674617878617422067072801774295417781027345502691250183003500364910581658487) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-181588195302163857674617878617422067072801774295417781027345502691250183003500364910581658487 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH2)) = N3.frac (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH2)) = q11EdgeS001G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 1 4 q11EdgeS001G020082P02AtanH2 q11EdgeS001G020082P02AtanH1 q11EdgeS001G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a44dd5a20432840 : q11EdgeS001G020082P02AtanH0 = N3.frac (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanH0_exact : hsum (-q11EdgeS001G020082P02AtanDown ^ 2) 0 6 = q11EdgeS001G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge8 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (-941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P02AtanH0 = N3.frac (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a44dd5a20432840
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P02AtanH1 = N3.frac (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f5de882fafaa41f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-941750664509873933649 : Int) * (291484712981405433754420520254516186967120103593062367548115058311370352585061449103720102847899 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-91501974048236148032604153661928513793242916877595048225290832067026072117788383103483989552018382831157703555017817 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH1) = N3.frac (-91501974048236148032604153661928513793242916877595048225290832067026072117788383103483989552018382831157703555017817) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-91501974048236148032604153661928513793242916877595048225290832067026072117788383103483989552018382831157703555017817 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH1)) = N3.frac (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P02AtanDown ^ 2)) * q11EdgeS001G020082P02AtanH1)) = q11EdgeS001G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P02AtanDown ^ 2) 0 5 q11EdgeS001G020082P02AtanH1 q11EdgeS001G020082P02AtanH0 q11EdgeS001G020082P02AtanH1_exact hBridge33
theorem q11EdgeS001G020082P02AtanP0_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b7a657b39880c3f : q11EdgeS001G020082P02AtanP1 = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP1_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP1 = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b7a657b39880c3f
  have hBridge2 : q11EdgeS001G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP0 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (941750664509873933649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (941750664509873933649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP0 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 0 q11EdgeS001G020082P02AtanP0 q11EdgeS001G020082P02AtanP1 q11EdgeS001G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb34aba700472bc4 : q11EdgeS001G020082P02AtanP2 = N3.frac (886894314104789127400446814086704854455201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP2_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP2 = N3.frac (886894314104789127400446814086704854455201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb34aba700472bc4
  have hBridge2 : q11EdgeS001G020082P02AtanP1 = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b7a657b39880c3f
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (941750664509873933649 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (886894314104789127400446814086704854455201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP1 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (886894314104789127400446814086704854455201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (886894314104789127400446814086704854455201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (886894314104789127400446814086704854455201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP1 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 1 q11EdgeS001G020082P02AtanP1 q11EdgeS001G020082P02AtanP2 q11EdgeS001G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ac28144ebd42b5b : q11EdgeS001G020082P02AtanP3 = N3.frac (835233309658214018972891997440150876993806889497001356716958449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP3_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP3 = N3.frac (835233309658214018972891997440150876993806889497001356716958449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ac28144ebd42b5b
  have hBridge2 : q11EdgeS001G020082P02AtanP2 = N3.frac (886894314104789127400446814086704854455201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb34aba700472bc4
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (886894314104789127400446814086704854455201 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (835233309658214018972891997440150876993806889497001356716958449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP2 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (835233309658214018972891997440150876993806889497001356716958449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (835233309658214018972891997440150876993806889497001356716958449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (835233309658214018972891997440150876993806889497001356716958449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP2 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 2 q11EdgeS001G020082P02AtanP2 q11EdgeS001G020082P02AtanP3 q11EdgeS001G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4c5324672269fd7 : q11EdgeS001G020082P02AtanP4 = N3.frac (786581524391404358531936522167174350101542528176465108256409624145325588698515950401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP4_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP4 = N3.frac (786581524391404358531936522167174350101542528176465108256409624145325588698515950401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4c5324672269fd7
  have hBridge2 : q11EdgeS001G020082P02AtanP3 = N3.frac (835233309658214018972891997440150876993806889497001356716958449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ac28144ebd42b5b
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (835233309658214018972891997440150876993806889497001356716958449 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (786581524391404358531936522167174350101542528176465108256409624145325588698515950401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP3 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (786581524391404358531936522167174350101542528176465108256409624145325588698515950401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786581524391404358531936522167174350101542528176465108256409624145325588698515950401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (786581524391404358531936522167174350101542528176465108256409624145325588698515950401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP3 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 3 q11EdgeS001G020082P02AtanP3 q11EdgeS001G020082P02AtanP4 q11EdgeS001G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e8a28274389d30cd : q11EdgeS001G020082P02AtanP5 = N3.frac (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP5_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP5 = N3.frac (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e8a28274389d30cd
  have hBridge2 : q11EdgeS001G020082P02AtanP4 = N3.frac (786581524391404358531936522167174350101542528176465108256409624145325588698515950401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4c5324672269fd7
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786581524391404358531936522167174350101542528176465108256409624145325588698515950401 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP4 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP4 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 4 q11EdgeS001G020082P02AtanP4 q11EdgeS001G020082P02AtanP5 q11EdgeS001G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a306e4d6c395eec1 : q11EdgeS001G020082P02AtanP6 = N3.frac (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanP6_exact : (q11EdgeS001G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P02AtanP6 = N3.frac (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a306e4d6c395eec1
  have hBridge2 : q11EdgeS001G020082P02AtanP5 = N3.frac (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e8a28274389d30cd
  have hBridge3 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30687956343 : Int) * (30687956343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (941750664509873933649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P02AtanDown ^ 2) = (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanDown) := pow_two q11EdgeS001G020082P02AtanDown
  have hBridge10 : (q11EdgeS001G020082P02AtanDown ^ 2) = N3.frac (941750664509873933649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (740763673286794666517017465964829172562841815603913316297304329365343008433457059650301802223527648943249 : Int) * (941750664509873933649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P02AtanP5 * (q11EdgeS001G020082P02AtanDown ^ 2)) = N3.frac (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P02AtanP5 * (q11EdgeS001G020082P02AtanDown ^ 2)) = q11EdgeS001G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P02AtanDown ^ 2) 5 q11EdgeS001G020082P02AtanP5 q11EdgeS001G020082P02AtanP6 q11EdgeS001G020082P02AtanP5_exact hBridge19
def q11EdgeS001G020082P02AtanSeries : QI := ⟨((10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Rat) / (455 * 2 ^ 507)), ((10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G020082P02AtanShifted : QI := ⟨((10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Rat) / (455 * 2 ^ 507)), ((10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G020082P02AtanPositive : QI := ⟨((5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS001G020082P02AtanValue : QI := ⟨((1665796543513 : Rat) / 1099511627776), ((1665796543515 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ff63576cc81cf57 : q11EdgeS001G020082P02AtanSeries.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1fa4396be84fafe : q11EdgeS001G020082P02AtanSeries.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanSeries_exact : atser q11EdgeS001G020082P02AtanRatio = q11EdgeS001G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P02AtanRatio q11EdgeS001G020082P02AtanDown q11EdgeS001G020082P02AtanUp q11EdgeS001G020082P02AtanH0 q11EdgeS001G020082P02AtanP6 q11EdgeS001G020082P02AtanSeries
    q11EdgeS001G020082P02AtanDown_exact q11EdgeS001G020082P02AtanUp_exact q11EdgeS001G020082P02AtanH0_exact q11EdgeS001G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02AtanDown = N3.frac (30687956343) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P02AtanUp = N3.frac (61375912687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P02AtanH0 = N3.frac (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a44dd5a20432840
  have hBridge7 : q11EdgeS001G020082P02AtanP6 = N3.frac (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a306e4d6c395eec1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30687956343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30687956343 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (30687956343 : Int) * (88168991905875397287472445670659766409585373048965005487978886393443390696035963386464472421390192652575688994732250023 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (2705726174413824557155735033556646267583933784858006889749851476947747495121844027561768166788149731490602110373488845679984745889 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) = N3.frac (2705726174413824557155735033556646267583933784858006889749851476947747495121844027561768166788149731490602110373488845679984745889) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30687956343 : Int) * (697614681562614027627080423415560119278352286870876905793540764688405774768351129103285862308232456064407701211343105592485601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) = N3.frac (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat)) = N3.frac (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2705726174413824557155735033556646267583933784858006889749851476947747495121844027561768166788149731490602110373488845679984745889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) - ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat))) = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2705726174413824557155735033556646267583933784858006889749851476947747495121844027561768166788149731490602110373488845679984745889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21408368892029346300779239918326663887305947644467682563119102758148632414360250388016393280364146821200209130926685440816237272344117143 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10630822257431961564831611778730176107466372515576884239553031883300220804735023273771006070686794173498560288839515250724720716630167498166165371240559013 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) + ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat))) = N3.frac (10630822257431961564831611778730176107466372515576884239553031883300220804735023273771006070686794173498560288839515250724720716630167498166165371240559013) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61375912687 : Int) * 549755813888 - (30687956343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082P02AtanUp - q11EdgeS001G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((10630822257431961564831611778730176107466372515576884239553031883300220804735023273771006070686794173498560288839515250724720716630167498166165371240559013 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) + ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P02AtanUp - q11EdgeS001G020082P02AtanDown)) = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P02AtanSeries.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ff63576cc81cf57
  have hBridge52 : q11EdgeS001G020082P02AtanSeries.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1fa4396be84fafe
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) - ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat))) = q11EdgeS001G020082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanH0) + ((q11EdgeS001G020082P02AtanDown * q11EdgeS001G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P02AtanUp - q11EdgeS001G020082P02AtanDown)) = q11EdgeS001G020082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f31e41675185d2ad : q11EdgeS001G020082P02AtanShifted.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b0041145bbbd0ae : q11EdgeS001G020082P02AtanShifted.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanShifted_exact : atanS q11EdgeS001G020082P02AtanReduced = q11EdgeS001G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P02AtanReduced q11EdgeS001G020082P02AtanRatio q11EdgeS001G020082P02AtanIndex q11EdgeS001G020082P02AtanSeries q11EdgeS001G020082P02AtanShifted
    q11EdgeS001G020082P02AtanIndex_exact q11EdgeS001G020082P02AtanRatio_exact q11EdgeS001G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02AtanSeries.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ff63576cc81cf57
  have hBridge5 : q11EdgeS001G020082P02AtanSeries.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1fa4396be84fafe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P02AtanSeries.lo) = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P02AtanSeries.hi) = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P02AtanShifted.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f31e41675185d2ad
  have hBridge17 : q11EdgeS001G020082P02AtanShifted.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b0041145bbbd0ae
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P02AtanSeries.lo) = q11EdgeS001G020082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P02AtanSeries.hi) = q11EdgeS001G020082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cf7f6f316a13ba5 : q11EdgeS001G020082P02AtanPositive.lo = N3.frac (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21375eed78173b9c : q11EdgeS001G020082P02AtanPositive.hi = N3.frac (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P02AtanPositive_exact : atanP q11EdgeS001G020082P02AtanMagnitude = q11EdgeS001G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P02AtanMagnitude q11EdgeS001G020082P02AtanReduced q11EdgeS001G020082P02AtanShifted q11EdgeS001G020082P02AtanPositive
    q11EdgeS001G020082P02AtanReduced_exact q11EdgeS001G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02AtanMagnitude = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (9524989785498197290741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8993294688648197290740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P02AtanShifted.lo = N3.frac (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f31e41675185d2ad
  have hBridge24 : q11EdgeS001G020082P02AtanShifted.hi = N3.frac (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b0041145bbbd0ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (10630822257605349698424602069901883473134816200771661113932006721391152984499371923815316783230097307885021329718143333446917983893037228260657091188601253 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P02AtanShifted.hi) = N3.frac (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (10630822257431960066245789336675935052919578232710412128136696770562441386397830203366737065469267012351030663349237766710081551762186641029556307152359003 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P02AtanShifted.lo) = N3.frac (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P02AtanPositive.lo = N3.frac (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cf7f6f316a13ba5
  have hBridge46 : q11EdgeS001G020082P02AtanPositive.hi = N3.frac (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21375eed78173b9c
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P02AtanShifted.hi) = q11EdgeS001G020082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P02AtanShifted.lo) = q11EdgeS001G020082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P02AtanValue_exact : atanI q11EdgeS001G020082P02AtanArgument = q11EdgeS001G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P02AtanArgument q11EdgeS001G020082P02AtanMagnitude q11EdgeS001G020082P02AtanPositive q11EdgeS001G020082P02AtanValue
    q11EdgeS001G020082P02AtanMagnitude_exact q11EdgeS001G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02AtanArgument = N3.frac (9524989785498197290741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (9524989785498197290741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9524989785498197290741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P02AtanPositive.lo = N3.frac (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cf7f6f316a13ba5
  have hBridge10 : q11EdgeS001G020082P02AtanPositive.hi = N3.frac (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21375eed78173b9c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1665796543513 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3077750377270070362412953397051813237768863633476421788616454209671427213448752885711652333395051354604078178951708886151363135994055141492791840995670159012133972475904 rfl
  have hInt13 : (5508982727537541717032493097853886683498599735983737125554150805371838543032825411186083254480087622521589110718381432973273790799352163550499766976897038249133465941679 : Int) * 1099511627776 < ((1665796543513 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 558462334137997388700331056211266875167103483099736607904291816900205787928510108604480215453304093402888230418505548197254666077179853231974956009129840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P02AtanPositive.lo) = N3.frac (1665796543513) 1099511627776 := root129_rdn_cert (1665796543513 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1665796543515 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3077781824882908208702646247328295603713757896174917526116355389074916026441590164065101967724585519772097904608281283735513299655694090254934981493085729395861018902527 rfl
  have hInt17 : (5508982727540848861829475368633406812373627942003662164062009007631597531695527517029401695475759305373685647683831888778082877304265418858822384491362448032632788207953 : Int) * 1099511627776 ≤ (1665796543515 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 558430886525159542410638205934784509222209220401240870404390637496716974935672830251030581123769928234868504761933150613104502415540904469831815511714270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS001G020082P02AtanPositive.hi) = N3.frac (1665796543515) 1099511627776 := root129_rup_cert (1665796543515 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P02AtanValue.lo = N3.frac (1665796543513) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082P02AtanValue.hi = N3.frac (1665796543515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665796543513 : Int) * 1099511627776 = (1665796543513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P02AtanPositive.lo) = q11EdgeS001G020082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665796543515 : Int) * 1099511627776 = (1665796543515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P02AtanPositive.hi) = q11EdgeS001G020082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P02 : EV := ⟨⟨((-567549104471 : Rat) / 1099511627776), ((-567549104467 : Rat) / 1099511627776)⟩, ⟨((1415912603641 : Rat) / 2199023255552), ((353978150911 : Rat) / 549755813888)⟩, ⟨((1665796543513 : Rat) / 1099511627776), ((1665796543515 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082P02AtU_exact : edge q11EdgeS001G020082P02U q11EdgeS001G020082Y = q11EdgeS001G020082P02 := by
  refine q11Edge082_exact q11EdgeS001G020082P02U q11EdgeS001G020082Y q11EdgeS001G020082P02LogArgument q11EdgeS001G020082P02AtanArgument q11EdgeS001G020082P02LogValue q11EdgeS001G020082P02AtanValue q11EdgeS001G020082P02
    q11EdgeS001G020082P02LogArgument_exact q11EdgeS001G020082P02AtanArgument_exact q11EdgeS001G020082P02LogValue_exact q11EdgeS001G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P02U = N3.frac (9524989785498197290741) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (9524989785498197290741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9524989785498197290741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P02LogValue.lo = N3.frac (1415912603641) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082P02LogValue.hi = N3.frac (353978150911) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415912603641 : Int) * (2199023255552 : Int) = (1415912603641 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) = N3.frac (1415912603641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (353978150911 : Int) * (549755813888 : Int) = (353978150911 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) = N3.frac (353978150911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P02AtanValue.lo = N3.frac (1665796543513) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082P02AtanValue.hi = N3.frac (1665796543515) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415912603641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783110651911 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783110651911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9524989785498197290741 : Int) * (-783110651911 : Int) * (11018825328384226446458843299840000 : Int) = (-7459120960367109334267478514256051 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7459120960367109334267478514256051) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1665796543513 : Int) * (8608457287800176911295971328 : Int) = (1383899772711780897240703125 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.lo) = N3.frac (1383899772711780897240703125) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7459120960367109334267478514256051 : Int) * 8608457287800176911295971328 + (1383899772711780897240703125 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-5687729251296029785799378514256051 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.lo)) = N3.frac (-5687729251296029785799378514256051) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((353978150911 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195777662977 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195777662977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9524989785498197290741 : Int) * (-195777662977 : Int) * (2754706332096056611614710824960000 : Int) = (-1864780240084633591227745980595957 : Int) * 5010781627963400045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1864780240084633591227745980595957) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1665796543515 : Int) * (8608457287800176911295971328 : Int) = (1383899772713442444418359375 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.hi) = N3.frac (1383899772713442444418359375) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1864780240084633591227745980595957 : Int) * 8608457287800176911295971328 + (1383899772713442444418359375 : Int) * 2754706332096056611614710824960000) * (2754706332096056611614710824960000 : Int) = (-1421932312816332009013870980595957 : Int) * 2754706332096056611614710824960000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.hi)) = N3.frac (-1421932312816332009013870980595957) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-567549104471 : Int) * 11018825328384226446458843299840000 ≤ (-5687729251296029785799378514256051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5172749659335864403879480916967424 rfl
  have hInt80 : (-5687729251296029785799378514256051 : Int) * 1099511627776 < ((-567549104471 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5846075669048362042579362382872575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.lo))) = N3.frac (-567549104471) 1099511627776 := root129_rdn_cert (-567549104471 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754706332096056611614710824960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-567549104467 : Int)-1) * 2754706332096056611614710824960000 < (-1421932312816332009013870980595957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468301127666029722923510286778367 rfl
  have hInt84 : (-1421932312816332009013870980595957 : Int) * 1099511627776 ≤ (-567549104467 : Int) * 2754706332096056611614710824960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286405204430026888691200538181632 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.hi))) = N3.frac (-567549104467) 1099511627776 := root129_rup_cert (-567549104467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P02.g.lo = N3.frac (-567549104471) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-567549104471 : Int) * 1099511627776 = (-567549104471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.lo))) = q11EdgeS001G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P02.g.hi = N3.frac (-567549104467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-567549104467 : Int) * 1099511627776 = (-567549104467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P02AtanValue.hi))) = q11EdgeS001G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P02.l.lo = N3.frac (1415912603641) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415912603641 : Int) * 2199023255552 = (1415912603641 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.lo) = q11EdgeS001G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P02.l.hi = N3.frac (353978150911) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (353978150911 : Int) * 549755813888 = (353978150911 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P02LogValue.hi) = q11EdgeS001G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P02.a.lo = N3.frac (1665796543513) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665796543513 : Int) * 1099511627776 = (1665796543513 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082P02AtanValue.lo = q11EdgeS001G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P02.a.hi = N3.frac (1665796543515) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665796543515 : Int) * 1099511627776 = (1665796543515 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082P02AtanValue.hi = q11EdgeS001G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P02_exact : edge (q11EdgeS001G020082X - pinnedEdge 2) q11EdgeS001G020082Y = q11EdgeS001G020082P02 := by
  rw [q11EdgeS001G020082P02U_exact]
  exact q11EdgeS001G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
