/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082P05U : Rat := ((237835325396727207797 : Rat) / 157660382952860702500)
def q11EdgeS003G003082P05LogArgument : Rat := ((57721296575800990522290597956404017593209 : Rat) / 24856796352842689605820228368793506250000)
def q11EdgeS003G003082P05AtanArgument : Rat := ((237835325396727207797 : Rat) / 33994919756250000000)
theorem q11EdgeS003G003082P05U_exact : q11EdgeS003G003082X - pinnedEdge 5 = q11EdgeS003G003082P05U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (28 : Int) * 315320765905721405000) * (157660382952860702500 : Int) = (237835325396727207797 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 5) = N3.frac (237835325396727207797) (157660382952860702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P05U = N3.frac (237835325396727207797) (157660382952860702500) := rfl
  have hInt9 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (237835325396727207797 : Int) * 157660382952860702500 = (237835325396727207797 : Int) * 157660382952860702500 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 5) = q11EdgeS003G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P05LogArgument_exact : q11EdgeS003G003082P05U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P05LogArgument := by
  have hBridge1 : q11EdgeS003G003082P05U = N3.frac (237835325396727207797) (157660382952860702500) := rfl
  have hInt2 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237835325396727207797 : Int) * (237835325396727207797 : Int) * (24856796352842689605820228368793506250000 : Int) = (56565642006567113962876535456404017593209 : Int) * 157660382952860702500 * 157660382952860702500 := rfl
  have hBridge6 : (q11EdgeS003G003082P05U * q11EdgeS003G003082P05U) = N3.frac (56565642006567113962876535456404017593209) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05U ^ 2) = (q11EdgeS003G003082P05U * q11EdgeS003G003082P05U) := pow_two q11EdgeS003G003082P05U
  have hBridge8 : (q11EdgeS003G003082P05U ^ 2) = N3.frac (56565642006567113962876535456404017593209) (24856796352842689605820228368793506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((56565642006567113962876535456404017593209 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 24856796352842689605820228368793506250000) * (24856796352842689605820228368793506250000 : Int) = (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P05U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P05LogArgument = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := rfl
  have hInt23 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 = (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P05U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P05AtanArgument_exact : q11EdgeS003G003082P05U / q11EdgeS003G003082Y = q11EdgeS003G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P05U = N3.frac (237835325396727207797) (157660382952860702500) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (237835325396727207797 : Int) * 63064153181144281 * (33994919756250000000 : Int) = (237835325396727207797 : Int) * 157660382952860702500 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P05U / q11EdgeS003G003082Y) = N3.frac (237835325396727207797) (33994919756250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P05AtanArgument = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hInt10 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237835325396727207797 : Int) * 33994919756250000000 = (237835325396727207797 : Int) * 33994919756250000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P05U / q11EdgeS003G003082Y) = q11EdgeS003G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P05LogK : Int := 1
def q11EdgeS003G003082P05LogDown : Rat := ((638308692867 : Rat) / 549755813888)
def q11EdgeS003G003082P05LogUp : Rat := ((1276617385735 : Rat) / 1099511627776)
def q11EdgeS003G003082P05LogY : Rat := ((88552878979 : Rat) / 1188064506755)
theorem q11EdgeS003G003082P05LogK_exact : logRed q11EdgeS003G003082P05LogArgument = q11EdgeS003G003082P05LogK := by
  have hBridge1 : q11EdgeS003G003082P05LogArgument = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := rfl
  have hInt2 : (24856796352842689605820228368793506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9294065709825158208419945255242835518311 : Int) * 57721296575800990522290597956404017593209 + (21582247189728803371522750927898411076763 : Int) * 24856796352842689605820228368793506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P05LogArgument.num = (57721296575800990522290597956404017593209 : Int) ∧ q11EdgeS003G003082P05LogArgument.den = (24856796352842689605820228368793506250000 : Nat) := N3.canonical hInt2 (-9294065709825158208419945255242835518311) (21582247189728803371522750927898411076763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57721296575800990522290597956404017593209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57721296575800990522290597956404017593209 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57721296575800990522290597956404017593209 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24856796352842689605820228368793506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24856796352842689605820228368793506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24856796352842689605820228368793506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49713592705685379211640456737587012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57721296575800990522290597956404017593209 : Int) * 1 * (49713592705685379211640456737587012500000 : Int) = (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (57721296575800990522290597956404017593209) (49713592705685379211640456737587012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49713592705685379211640456737587012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49713592705685379211640456737587012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57721296575800990522290597956404017593209 : Int) * 3 ≤ (4 : Int) * 49713592705685379211640456737587012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25690481095338545279690033081135997220373 rfl
  have hBridge42 : (q11EdgeS003G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49713592705685379211640456737587012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49713592705685379211640456737587012499999 rfl
  have hInt45 : (2 : Int) * 49713592705685379211640456737587012500000 ≤ (57721296575800990522290597956404017593209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73736704316032213143590880394038027779627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57721296575800990522290597956404017593209 : Int) - (Nat.log2 24856796352842689605820228368793506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G003082P05LogDown_exact : rdn (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK) = q11EdgeS003G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogArgument = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := rfl
  have hInt10 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49713592705685379211640456737587012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57721296575800990522290597956404017593209 : Int) * 1 * (49713592705685379211640456737587012500000 : Int) = (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK) = N3.frac (57721296575800990522290597956404017593209) (49713592705685379211640456737587012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49713592705685379211640456737587012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276617385734 : Int) * 49713592705685379211640456737587012500000 ≤ (57721296575800990522290597956404017593209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23281572326013989258102114314189718373184 rfl
  have hInt18 : (57721296575800990522290597956404017593209 : Int) * 1099511627776 < ((1276617385734 : Int)+1) * 49713592705685379211640456737587012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26432020379671389953538342423397294126815 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK)) = N3.frac (1276617385734) 1099511627776 := root129_rdn_cert (1276617385734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P05LogDown = N3.frac (638308692867) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276617385734 : Int) * 549755813888 = (638308692867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK)) = q11EdgeS003G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P05LogUp_exact : rup (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK) = q11EdgeS003G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogArgument = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := rfl
  have hInt10 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49713592705685379211640456737587012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57721296575800990522290597956404017593209 : Int) * 1 * (49713592705685379211640456737587012500000 : Int) = (57721296575800990522290597956404017593209 : Int) * 24856796352842689605820228368793506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK) = N3.frac (57721296575800990522290597956404017593209) (49713592705685379211640456737587012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49713592705685379211640456737587012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276617385735 : Int)-1) * 49713592705685379211640456737587012500000 < (57721296575800990522290597956404017593209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23281572326013989258102114314189718373183 rfl
  have hInt18 : (57721296575800990522290597956404017593209 : Int) * 1099511627776 ≤ (1276617385735 : Int) * 49713592705685379211640456737587012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26432020379671389953538342423397294126816 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK)) = N3.frac (1276617385735) 1099511627776 := root129_rup_cert (1276617385735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P05LogUp = N3.frac (1276617385735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276617385735 : Int) * 1099511627776 = (1276617385735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P05LogArgument / pow2z q11EdgeS003G003082P05LogK)) = q11EdgeS003G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P05LogY_exact : logCoordinate q11EdgeS003G003082P05LogDown = q11EdgeS003G003082P05LogY := by
  have hBridge1 : q11EdgeS003G003082P05LogDown = N3.frac (638308692867) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638308692867 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88552878979 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P05LogDown - (1 : Rat)) = N3.frac (88552878979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638308692867 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188064506755 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P05LogDown + (1 : Rat)) = N3.frac (1188064506755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88552878979 : Int) * 549755813888 * (1188064506755 : Int) = (88552878979 : Int) * 549755813888 * (1188064506755 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P05LogDown - (1 : Rat)) / (q11EdgeS003G003082P05LogDown + (1 : Rat))) = N3.frac (88552878979) (1188064506755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P05LogDown = ((q11EdgeS003G003082P05LogDown - (1 : Rat)) / (q11EdgeS003G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P05LogDown = N3.frac (88552878979) (1188064506755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt23 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88552878979 : Int) * 1188064506755 = (88552878979 : Int) * 1188064506755 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P05LogDown = q11EdgeS003G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P05LogH0 : Rat := ((555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084 : Rat) / 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875)
def q11EdgeS003G003082P05LogH1 : Rat := ((131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649 : Rat) / 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875)
def q11EdgeS003G003082P05LogH2 : Rat := ((55902694659299013747646918066040391470312121928712880520091087689171448864 : Rat) / 278403906025132382006131625293322712503696876452071899941568662399445296875)
def q11EdgeS003G003082P05LogH3 : Rat := ((28299467462423888055464561110133302159796438690729 : Rat) / 197240130396450692072202988447623050522024218561875)
def q11EdgeS003G003082P05LogH4 : Rat := ((15597044505700240627672244 : Rat) / 139738229948889142622372475)
def q11EdgeS003G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P05LogP1 : Rat := ((7841612375469420082441 : Rat) / 1411497272211001440630025)
def q11EdgeS003G003082P05LogP2 : Rat := ((61490884647115161280306086828548915236518481 : Rat) / 1992324549459097899719222105531545964868931500625)
def q11EdgeS003G003082P05LogP3 : Rat := ((482187682027380812886187874463595971400280908548530001364840092121 : Rat) / 2812160666920529111173046720134572853572695721738099999409784468681265625)
def q11EdgeS003G003082P05LogP4 : Rat := ((3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361 : Rat) / 3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625)
def q11EdgeS003G003082P05LogP5 : Rat := ((29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201 : Rat) / 5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625)
def q11EdgeS003G003082P05LogP6 : Rat := ((232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641 : Rat) / 7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625)
theorem q11EdgeS003G003082P05LogH6_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 6 0 = q11EdgeS003G003082P05LogH6 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P05LogH5_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 5 1 = q11EdgeS003G003082P05LogH5 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411497272211001440630025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH6)) = q11EdgeS003G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 5 0 q11EdgeS003G003082P05LogH6 q11EdgeS003G003082P05LogH5 q11EdgeS003G003082P05LogH6_exact hBridge32
theorem q11EdgeS003G003082P05LogH4_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 4 2 = q11EdgeS003G003082P05LogH4 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH4 = N3.frac (15597044505700240627672244) (139738229948889142622372475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15526469994321015846930275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (1 : Int) * (15526469994321015846930275 : Int) = (7841612375469420082441 : Int) * 1411497272211001440630025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH5) = N3.frac (7841612375469420082441) (15526469994321015846930275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15526469994321015846930275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139738229948889142622372475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15526469994321015846930275 + (7841612375469420082441 : Int) * 9) * (139738229948889142622372475 : Int) = (15597044505700240627672244 : Int) * 9 * 15526469994321015846930275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH5)) = N3.frac (15597044505700240627672244) (139738229948889142622372475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139738229948889142622372475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139738229948889142622372475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15597044505700240627672244 : Int) * 139738229948889142622372475 = (15597044505700240627672244 : Int) * 139738229948889142622372475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH5)) = q11EdgeS003G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 4 1 q11EdgeS003G003082P05LogH5 q11EdgeS003G003082P05LogH4 q11EdgeS003G003082P05LogH5_exact hBridge32
theorem q11EdgeS003G003082P05LogH3_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 3 3 = q11EdgeS003G003082P05LogH3 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH3 = N3.frac (28299467462423888055464561110133302159796438690729) (197240130396450692072202988447623050522024218561875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH4 = N3.frac (15597044505700240627672244) (139738229948889142622372475) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139738229948889142622372475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (15597044505700240627672244 : Int) * (197240130396450692072202988447623050522024218561875 : Int) = (122305977216646330864134189044294942364407467604 : Int) * 1411497272211001440630025 * 139738229948889142622372475 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH4) = N3.frac (122305977216646330864134189044294942364407467604) (197240130396450692072202988447623050522024218561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197240130396450692072202988447623050522024218561875 + (122305977216646330864134189044294942364407467604 : Int) * 7) * (197240130396450692072202988447623050522024218561875 : Int) = (28299467462423888055464561110133302159796438690729 : Int) * 7 * 197240130396450692072202988447623050522024218561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH4)) = N3.frac (28299467462423888055464561110133302159796438690729) (197240130396450692072202988447623050522024218561875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28299467462423888055464561110133302159796438690729 : Int) * 197240130396450692072202988447623050522024218561875 = (28299467462423888055464561110133302159796438690729 : Int) * 197240130396450692072202988447623050522024218561875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH4)) = q11EdgeS003G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 3 2 q11EdgeS003G003082P05LogH4 q11EdgeS003G003082P05LogH3 q11EdgeS003G003082P05LogH4_exact hBridge32
theorem q11EdgeS003G003082P05LogH2_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 2 4 = q11EdgeS003G003082P05LogH2 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH2 = N3.frac (55902694659299013747646918066040391470312121928712880520091087689171448864) (278403906025132382006131625293322712503696876452071899941568662399445296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH3 = N3.frac (28299467462423888055464561110133302159796438690729) (197240130396450692072202988447623050522024218561875) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197240130396450692072202988447623050522024218561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (28299467462423888055464561110133302159796438690729 : Int) * (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) = (221913454272537346420593007375848969572746638298500531777355209282389489 : Int) * 1411497272211001440630025 * 197240130396450692072202988447623050522024218561875 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH3) = N3.frac (221913454272537346420593007375848969572746638298500531777355209282389489) (278403906025132382006131625293322712503696876452071899941568662399445296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278403906025132382006131625293322712503696876452071899941568662399445296875 + (221913454272537346420593007375848969572746638298500531777355209282389489 : Int) * 5) * (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) = (55902694659299013747646918066040391470312121928712880520091087689171448864 : Int) * 5 * 278403906025132382006131625293322712503696876452071899941568662399445296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH3)) = N3.frac (55902694659299013747646918066040391470312121928712880520091087689171448864) (278403906025132382006131625293322712503696876452071899941568662399445296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55902694659299013747646918066040391470312121928712880520091087689171448864 : Int) * 278403906025132382006131625293322712503696876452071899941568662399445296875 = (55902694659299013747646918066040391470312121928712880520091087689171448864 : Int) * 278403906025132382006131625293322712503696876452071899941568662399445296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH3)) = q11EdgeS003G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 2 3 q11EdgeS003G003082P05LogH3 q11EdgeS003G003082P05LogH2 q11EdgeS003G003082P05LogH3_exact hBridge32
theorem q11EdgeS003G003082P05LogH1_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 1 5 = q11EdgeS003G003082P05LogH1 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH1 = N3.frac (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649) (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH2 = N3.frac (55902694659299013747646918066040391470312121928712880520091087689171448864) (278403906025132382006131625293322712503696876452071899941568662399445296875) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278403906025132382006131625293322712503696876452071899941568662399445296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (55902694659299013747646918066040391470312121928712880520091087689171448864 : Int) * (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) = (438367262262447402564485393277963809651764233275133621188020753649376728248502313708722295797024 : Int) * 1411497272211001440630025 * 278403906025132382006131625293322712503696876452071899941568662399445296875 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH2) = N3.frac (438367262262447402564485393277963809651764233275133621188020753649376728248502313708722295797024) (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 + (438367262262447402564485393277963809651764233275133621188020753649376728248502313708722295797024 : Int) * 3) * (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) = (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649 : Int) * 3 * 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH2)) = N3.frac (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649) (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649 : Int) * 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 = (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649 : Int) * 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH2)) = q11EdgeS003G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 1 4 q11EdgeS003G003082P05LogH2 q11EdgeS003G003082P05LogH1 q11EdgeS003G003082P05LogH2_exact hBridge32
theorem q11EdgeS003G003082P05LogH0_exact : hsum (q11EdgeS003G003082P05LogY ^ 2) 0 6 = q11EdgeS003G003082P05LogH0 := by
  have hBridge1 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt2 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge6 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge8 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P05LogH0 = N3.frac (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084) (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P05LogH1 = N3.frac (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649) (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875) := rfl
  have hInt19 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7841612375469420082441 : Int) * (131427151904716562698846387413897663561136105225085871526325358365459214474293913770396396683687649 : Int) * (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) = (1030600780848724763408835108807694782200018317810341322756874529108086733005105007074469442367578050709562370193473471209 : Int) * 1411497272211001440630025 * 392966353927362345888845706061859099254453022975432213715412012835429513238136234370063023163671875 := rfl
  have hBridge23 : ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH1) = N3.frac (1030600780848724763408835108807694782200018317810341322756874529108086733005105007074469442367578050709562370193473471209) (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 + (1030600780848724763408835108807694782200018317810341322756874529108086733005105007074469442367578050709562370193473471209 : Int) * 1) * (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) = (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084 : Int) * 1 * 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH1)) = N3.frac (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084) (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084 : Int) * 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 = (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084 : Int) * 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P05LogY ^ 2) * q11EdgeS003G003082P05LogH1)) = q11EdgeS003G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 0 5 q11EdgeS003G003082P05LogH1 q11EdgeS003G003082P05LogH0 q11EdgeS003G003082P05LogH1_exact hBridge32
theorem q11EdgeS003G003082P05LogP0_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P05LogP0 := by
  have hBridge1 : q11EdgeS003G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P05LogP1_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P05LogP1 := by
  have hBridge1 : q11EdgeS003G003082P05LogP1 = N3.frac (7841612375469420082441) (1411497272211001440630025) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7841612375469420082441 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP0 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7841612375469420082441 : Int) * 1411497272211001440630025 = (7841612375469420082441 : Int) * 1411497272211001440630025 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP0 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 0 q11EdgeS003G003082P05LogP0 q11EdgeS003G003082P05LogP1 q11EdgeS003G003082P05LogP0_exact hBridge19
theorem q11EdgeS003G003082P05LogP2_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P05LogP2 := by
  have hBridge1 : q11EdgeS003G003082P05LogP2 = N3.frac (61490884647115161280306086828548915236518481) (1992324549459097899719222105531545964868931500625) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP1 = N3.frac (7841612375469420082441) (1411497272211001440630025) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1992324549459097899719222105531545964868931500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7841612375469420082441 : Int) * (7841612375469420082441 : Int) * (1992324549459097899719222105531545964868931500625 : Int) = (61490884647115161280306086828548915236518481 : Int) * 1411497272211001440630025 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP1 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (61490884647115161280306086828548915236518481) (1992324549459097899719222105531545964868931500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1992324549459097899719222105531545964868931500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1992324549459097899719222105531545964868931500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61490884647115161280306086828548915236518481 : Int) * 1992324549459097899719222105531545964868931500625 = (61490884647115161280306086828548915236518481 : Int) * 1992324549459097899719222105531545964868931500625 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP1 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 1 q11EdgeS003G003082P05LogP1 q11EdgeS003G003082P05LogP2 q11EdgeS003G003082P05LogP1_exact hBridge19
theorem q11EdgeS003G003082P05LogP3_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P05LogP3 := by
  have hBridge1 : q11EdgeS003G003082P05LogP3 = N3.frac (482187682027380812886187874463595971400280908548530001364840092121) (2812160666920529111173046720134572853572695721738099999409784468681265625) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP2 = N3.frac (61490884647115161280306086828548915236518481) (1992324549459097899719222105531545964868931500625) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (1992324549459097899719222105531545964868931500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2812160666920529111173046720134572853572695721738099999409784468681265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61490884647115161280306086828548915236518481 : Int) * (7841612375469420082441 : Int) * (2812160666920529111173046720134572853572695721738099999409784468681265625 : Int) = (482187682027380812886187874463595971400280908548530001364840092121 : Int) * 1992324549459097899719222105531545964868931500625 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP2 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (482187682027380812886187874463595971400280908548530001364840092121) (2812160666920529111173046720134572853572695721738099999409784468681265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2812160666920529111173046720134572853572695721738099999409784468681265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2812160666920529111173046720134572853572695721738099999409784468681265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482187682027380812886187874463595971400280908548530001364840092121 : Int) * 2812160666920529111173046720134572853572695721738099999409784468681265625 = (482187682027380812886187874463595971400280908548530001364840092121 : Int) * 2812160666920529111173046720134572853572695721738099999409784468681265625 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP2 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 2 q11EdgeS003G003082P05LogP2 q11EdgeS003G003082P05LogP3 q11EdgeS003G003082P05LogP2_exact hBridge19
theorem q11EdgeS003G003082P05LogP4_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P05LogP4 := by
  have hBridge1 : q11EdgeS003G003082P05LogP4 = N3.frac (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361) (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP3 = N3.frac (482187682027380812886187874463595971400280908548530001364840092121) (2812160666920529111173046720134572853572695721738099999409784468681265625) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (2812160666920529111173046720134572853572695721738099999409784468681265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482187682027380812886187874463595971400280908548530001364840092121 : Int) * (7841612375469420082441 : Int) * (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 : Int) = (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361 : Int) * 2812160666920529111173046720134572853572695721738099999409784468681265625 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP3 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361) (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361 : Int) * 3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 = (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361 : Int) * 3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP3 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 3 q11EdgeS003G003082P05LogP3 q11EdgeS003G003082P05LogP4 q11EdgeS003G003082P05LogP3_exact hBridge19
theorem q11EdgeS003G003082P05LogP5_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P05LogP5 := by
  have hBridge1 : q11EdgeS003G003082P05LogP5 = N3.frac (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201) (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP4 = N3.frac (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361) (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3781128894684823052615218098173016563513504630498431489062706291162218675937221854547361 : Int) * (7841612375469420082441 : Int) * (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 : Int) = (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201 : Int) * 3969357110377397433220663697594536356105586090660931451670828412479085992304406407778414375390625 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP4 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201) (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201 : Int) * 5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 = (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201 : Int) * 5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP4 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 4 q11EdgeS003G003082P05LogP4 q11EdgeS003G003082P05LogP5 q11EdgeS003G003082P05LogP4_exact hBridge19
theorem q11EdgeS003G003082P05LogP6_exact : (q11EdgeS003G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P05LogP6 := by
  have hBridge1 : q11EdgeS003G003082P05LogP6 = N3.frac (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641) (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625) := rfl
  have hBridge2 : q11EdgeS003G003082P05LogP5 = N3.frac (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201) (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625) := rfl
  have hBridge3 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hInt4 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge8 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge10 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge9.trans hBridge8
  have hInt11 : (5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29650147133805518011535767196027624535823044056862470638989203756285013078701371658301956587094504111358988201 : Int) * (7841612375469420082441 : Int) * (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 : Int) = (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641 : Int) * 5602736733729039436115432998511504724560875664276678645941223111006809174055997422990746294037507403059717954355478515625 * 1411497272211001440630025 := rfl
  have hBridge15 : (q11EdgeS003G003082P05LogP5 * (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641) (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641 : Int) * 7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 = (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641 : Int) * 7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 := rfl
  have hBridge19 : (q11EdgeS003G003082P05LogP5 * (q11EdgeS003G003082P05LogY ^ 2)) = q11EdgeS003G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05LogY ^ 2) 5 q11EdgeS003G003082P05LogP5 q11EdgeS003G003082P05LogP6 q11EdgeS003G003082P05LogP5_exact hBridge19
def q11EdgeS003G003082P05LogPositive : QI := ⟨((57895814633 : Rat) / 68719476736), ((463166517065 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P05LogPositive_exact : logPos q11EdgeS003G003082P05LogArgument q11EdgeS003G003082P05LogK = q11EdgeS003G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P05LogArgument q11EdgeS003G003082P05LogK q11EdgeS003G003082P05LogDown q11EdgeS003G003082P05LogUp q11EdgeS003G003082P05LogY q11EdgeS003G003082P05LogH0 q11EdgeS003G003082P05LogP6 q11EdgeS003G003082P05LogPositive
    q11EdgeS003G003082P05LogDown_exact q11EdgeS003G003082P05LogUp_exact q11EdgeS003G003082P05LogY_exact q11EdgeS003G003082P05LogH0_exact q11EdgeS003G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05LogDown = N3.frac (638308692867) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P05LogUp = N3.frac (1276617385735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P05LogY = N3.frac (88552878979) (1188064506755) := rfl
  have hBridge7 : q11EdgeS003G003082P05LogH0 = N3.frac (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084) (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875) := rfl
  have hBridge8 : q11EdgeS003G003082P05LogP6 = N3.frac (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641) (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638308692867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638308692866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188064506755 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188064506754 rfl
  have hInt15 : (0 : Int) * 1188064506755 ≤ (88552878979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88552878979 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88552878979 : Int) * (555701537420023628938836701961446662513726709081201527270937962518782194964548849883158352552080810953621639851385846518084 : Int) * (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) = (49208970991599592304741208661835478229341497195547579128333337538742557725155677499036959883837427847004234655515294412149360986956236 : Int) * 1188064506755 * 554670936639174904175427866852638967731526690763391185948181087989674108231543744876083883109713232902912077481192373046875 := rfl
  have hBridge21 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0) = N3.frac (49208970991599592304741208661835478229341497195547579128333337538742557725155677499036959883837427847004234655515294412149360986956236) (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49208970991599592304741208661835478229341497195547579128333337538742557725155677499036959883837427847004234655515294412149360986956236 : Int) * (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) = (98417941983199184609482417323670956458682994391095158256666675077485115450311354998073919767674855694008469311030588824298721973912472 : Int) * 1 * 658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) = N3.frac (98417941983199184609482417323670956458682994391095158256666675077485115450311354998073919767674855694008469311030588824298721973912472) (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9395508303882480839357183756960713328613018911140366535116711380073446770290213360107830416230288082090551658102484534368658266827107352453672329774169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88552878979 : Int) * (232504960698938505394483030922525101628143084003782401134731853725834296561165782636511655365132914077306525061052737060859766278641 : Int) * (9395508303882480839357183756960713328613018911140366535116711380073446770290213360107830416230288082090551658102484534368658266827107352453672329774169921875 : Int) = (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 1188064506755 * 7908247616574915073544940056002551418980858426394078658881491736626227018297449213833559522050017916234918755619419939034855917878747851806640625 := rfl
  have hBridge31 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) = N3.frac (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539) (9395508303882480839357183756960713328613018911140366535116711380073446770290213360107830416230288082090551658102484534368658266827107352453672329774169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188064506755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88552878979 : Int) * (88552878979 : Int) * (1411497272211001440630025 : Int) = (7841612375469420082441 : Int) * 1188064506755 * 1188064506755 := rfl
  have hBridge36 : (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) = N3.frac (7841612375469420082441) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082P05LogY ^ 2) = (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogY) := pow_two q11EdgeS003G003082P05LogY
  have hBridge38 : (q11EdgeS003G003082P05LogY ^ 2) = N3.frac (7841612375469420082441) (1411497272211001440630025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411497272211001440630025 - (7841612375469420082441 : Int) * 1) * (1411497272211001440630025 : Int) = (1403655659835532020547584 : Int) * 1 * 1411497272211001440630025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2)) = N3.frac (1403655659835532020547584) (1411497272211001440630025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9395508303882480839357183756960713328613018911140366535116711380073446770290213360107830416230288082090551658102484534368658266827107352453672329774169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411497272211001440630025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9343311296038361592113961726232841212232902272674314164142960711429522905538433413367573728539181799009128292558160524580524212789690377920367820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403655659835532020547584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 1411497272211001440630025 * (9343311296038361592113961726232841212232902272674314164142960711429522905538433413367573728539181799009128292558160524580524212789690377920367820800000000000 : Int) = (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 9395508303882480839357183756960713328613018911140366535116711380073446770290213360107830416230288082090551658102484534368658266827107352453672329774169921875 * (1403655659835532020547584 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))) = N3.frac (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539) (9343311296038361592113961726232841212232902272674314164142960711429522905538433413367573728539181799009128292558160524580524212789690377920367820800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9343311296038361592113961726232841212232902272674314164142960711429522905538433413367573728539181799009128292558160524580524212789690377920367820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * (4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 : Int) = (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 1 * 9343311296038361592113961726232841212232902272674314164142960711429522905538433413367573728539181799009128292558160524580524212789690377920367820800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2)))) = N3.frac (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539) (4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276617385735 : Int) * 549755813888 - (638308692867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276617385734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638308692867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276617385734 : Int) = (1 : Int) * 1099511627776 * (638308692867 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) / q11EdgeS003G003082P05LogDown) = N3.frac (1) (1276617385734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98417941983199184609482417323670956458682994391095158256666675077485115450311354998073919767674855694008469311030588824298721973912472 : Int) * 4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 - (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625) * (154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000 : Int) = (23024150215679747284313491131562220342665377607349441627727954891848397917092023261015572964427419390235241122430744862476318662776994511327200631304423455821 : Int) * 658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 * 4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) = N3.frac (23024150215679747284313491131562220342665377607349441627727954891848397917092023261015572964427419390235241122430744862476318662776994511327200631304423455821) (154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23024150215679747284313491131562220342665377607349441627727954891848397917092023261015572964427419390235241122430744862476318662776994511327200631304423455821 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000) * (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Int) = (1268388020192746564559265527390347999116601965171327231447829762267495552343707527335060257476903696793185496026031712424963519343081908991038505431502871430586417381 : Int) * 154164636384632966269880368482841880001842887499126183708358851738587127941384151320564966520896499683650616827209648655578649511029891235686069043200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogK : Rat) * L2.lo)) = N3.frac (1268388020192746564559265527390347999116601965171327231447829762267495552343707527335060257476903696793185496026031712424963519343081908991038505431502871430586417381) (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98417941983199184609482417323670956458682994391095158256666675077485115450311354998073919767674855694008469311030588824298721973912472 : Int) * 4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 + (20588983646790252721960794491551480049566630378282773745933942116600134709188509420966836164271570996537330164018433611287023040962721665587539 : Int) * 658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625) * (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) = (4604830043136221231446835857648373951020364001006542605066584310983125911454343773981275881209840640284416609223303265253428775879067890969580834186870446679 : Int) * 658984852749555189939354098623362329468048619124925763744640251291871423929303504588410157182746527598294674135825159473203503369140625 * 4671655648019180796056980863116420606116451136337157082071480355714761452769216706683786864269590899504564146279080262290262106394845188960183910400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) = N3.frac (4604830043136221231446835857648373951020364001006542605066584310983125911454343773981275881209840640284416609223303265253428775879067890969580834186870446679) (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276617385734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4604830043136221231446835857648373951020364001006542605066584310983125911454343773981275881209840640284416609223303265253428775879067890969580834186870446679 : Int) * 1276617385734 + (1 : Int) * 30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000) * (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) = (4604830043160373281717715560853379553810345012860397716713129516689460225050792281854669463019038784845347730985370354753455196119378449991004491146870446679 : Int) * 30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 * 1276617385734 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) / q11EdgeS003G003082P05LogDown)) = N3.frac (4604830043160373281717715560853379553810345012860397716713129516689460225050792281854669463019038784845347730985370354753455196119378449991004491146870446679) (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4604830043160373281717715560853379553810345012860397716713129516689460225050792281854669463019038784845347730985370354753455196119378449991004491146870446679 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000) * (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Int) = (1268388020193939134133769934705673295919885440029094700547825226907124745623690896475649725041446262079436106367994636360262424954870067069977963184832545930681007899 : Int) * 30832927276926593253976073696568376000368577499825236741671770347717425588276830264112993304179299936730123365441929731115729902205978247137213808640000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) / q11EdgeS003G003082P05LogDown)) + ((q11EdgeS003G003082P05LogK : Rat) * L2.hi)) = N3.frac (1268388020193939134133769934705673295919885440029094700547825226907124745623690896475649725041446262079436106367994636360262424954870067069977963184832545930681007899) (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (926333034128 : Int) * 1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 ≤ (1268388020192746564559265527390347999116601965171327231447829762267495552343707527335060257476903696793185496026031712424963519343081908991038505431502871430586417381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1117622325862526923910122229186275339081075244082453367340306271296369851746828033526891719345577746733543461849745684851109474322991918444241132662117568819448774656 rfl
  have hInt114 : (1268388020192746564559265527390347999116601965171327231447829762267495552343707527335060257476903696793185496026031712424963519343081908991038505431502871430586417381 : Int) * 1099511627776 < ((926333034128 : Int)+1) * 1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387891701331154387319178244278977395311921704151200770436635640213270069555751569213000531835052132989607093103473540301025774808159363154255635337882431180551225343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogK : Rat) * L2.lo))) = N3.frac (926333034128) 1099511627776 := root129_rdn_cert (926333034128 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((926333034130 : Int)-1) * 1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 < (1268388020193939134133769934705673295919885440029094700547825226907124745623690896475649725041446262079436106367994636360262424954870067069977963184832545930681007899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923352412768318208440260954849565307113558323284594269699507900110964652422460104838349766889107835975547402037497874027553048647368934964038658225359855237803802623 rfl
  have hInt118 : (1268388020193939134133769934705673295919885440029094700547825226907124745623690896475649725041446262079436106367994636360262424954870067069977963184832545930681007899 : Int) * 1099511627776 ≤ (926333034130 : Int) * 1505514027193681311229300473465252734392996948233654137776941911509639921302579602739892251180629879723150554953219225152135249131151281598496768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582161614425363102789039518615687427279438624949059868077434011398675268880119497901542484291522043747603152915721351124582200483782346634458109774640144762196197376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) / q11EdgeS003G003082P05LogDown)) + ((q11EdgeS003G003082P05LogK : Rat) * L2.hi))) = N3.frac (926333034130) 1099511627776 := root129_rup_cert (926333034130 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082P05LogPositive.lo = N3.frac (57895814633) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G003082P05LogPositive.hi = N3.frac (463166517065) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (926333034128 : Int) * 68719476736 = (57895814633 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogK : Rat) * L2.lo))) = q11EdgeS003G003082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (926333034130 : Int) * 549755813888 = (463166517065 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P05LogY * q11EdgeS003G003082P05LogP6) / ((1 : Rat) - (q11EdgeS003G003082P05LogY ^ 2))))) + ((q11EdgeS003G003082P05LogUp - q11EdgeS003G003082P05LogDown) / q11EdgeS003G003082P05LogDown)) + ((q11EdgeS003G003082P05LogK : Rat) * L2.hi))) = q11EdgeS003G003082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082P05LogValue : QI := ⟨((57895814633 : Rat) / 68719476736), ((463166517065 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P05LogValue_exact : logI q11EdgeS003G003082P05LogArgument = q11EdgeS003G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P05LogArgument q11EdgeS003G003082P05LogK q11EdgeS003G003082P05LogPositive q11EdgeS003G003082P05LogValue q11EdgeS003G003082P05LogK_exact q11EdgeS003G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05LogArgument = N3.frac (57721296575800990522290597956404017593209) (24856796352842689605820228368793506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24856796352842689605820228368793506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24856796352842689605820228368793506249999 rfl
  have hInt7 : (0 : Int) * 24856796352842689605820228368793506250000 < (57721296575800990522290597956404017593209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57721296575800990522290597956404017593208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P05LogPositive.lo = N3.frac (57895814633) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G003082P05LogPositive.hi = N3.frac (463166517065) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082P05LogValue.lo = N3.frac (57895814633) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G003082P05LogValue.hi = N3.frac (463166517065) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57895814633 : Int) * 68719476736 = (57895814633 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G003082P05LogPositive.lo = q11EdgeS003G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463166517065 : Int) * 549755813888 = (463166517065 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082P05LogPositive.hi = q11EdgeS003G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P05AtanMagnitude : Rat := ((237835325396727207797 : Rat) / 33994919756250000000)
def q11EdgeS003G003082P05AtanReduced : Rat := ((33994919756250000000 : Rat) / 237835325396727207797)
def q11EdgeS003G003082P05AtanRatio : Rat := ((-101855646371727207797 : Rat) / 985336221343158831188)
def q11EdgeS003G003082P05AtanDown : Rat := ((-56829062565 : Rat) / 549755813888)
def q11EdgeS003G003082P05AtanUp : Rat := ((-113658125129 : Rat) / 1099511627776)
def q11EdgeS003G003082P05AtanIndex : Nat := 1
theorem q11EdgeS003G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P05AtanArgument = q11EdgeS003G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P05AtanArgument = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt5 : (0 : Int) * 33994919756250000000 ≤ (237835325396727207797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237835325396727207797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P05AtanMagnitude = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hInt8 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (237835325396727207797 : Int) * 33994919756250000000 = (237835325396727207797 : Int) * 33994919756250000000 := rfl
  have hBridge11 : q11EdgeS003G003082P05AtanArgument = q11EdgeS003G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P05AtanMagnitude = q11EdgeS003G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P05AtanMagnitude = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt5 : (1 : Int) * 33994919756250000000 < (237835325396727207797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203840405640477207796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 33994919756250000000 * (237835325396727207797 : Int) = (33994919756250000000 : Int) * 1 * (237835325396727207797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P05AtanMagnitude) = N3.frac (33994919756250000000) (237835325396727207797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P05AtanReduced = N3.frac (33994919756250000000) (237835325396727207797) := rfl
  have hInt14 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (33994919756250000000 : Int) * 237835325396727207797 = (33994919756250000000 : Int) * 237835325396727207797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P05AtanMagnitude) = q11EdgeS003G003082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P05AtanIndex_exact : atIdx q11EdgeS003G003082P05AtanReduced = q11EdgeS003G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P05AtanReduced = N3.frac (33994919756250000000) (237835325396727207797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (237835325396727207797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237835325396727207796 rfl
  have hInt12 : (1 : Int) * 237835325396727207797 ≤ (33994919756250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34124032653272792203 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (237835325396727207797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237835325396727207796 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (33994919756250000000 : Int) * 8 < (3 : Int) * 237835325396727207797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441546618140181623390 rfl
  have hBridge25 : q11EdgeS003G003082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G003082P05AtanIndex]
theorem q11EdgeS003G003082P05AtanRatio_exact : (q11EdgeS003G003082P05AtanReduced - (q11EdgeS003G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P05AtanReduced * ((q11EdgeS003G003082P05AtanIndex : Rat) / 4)) = q11EdgeS003G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P05AtanReduced = N3.frac (33994919756250000000) (237835325396727207797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G003082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G003082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951341301586908831188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((33994919756250000000 : Int) * 4 - (1 : Int) * 237835325396727207797) * (951341301586908831188 : Int) = (-101855646371727207797 : Int) * 237835325396727207797 * 4 := rfl
  have hBridge16 : (q11EdgeS003G003082P05AtanReduced - ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-101855646371727207797) (951341301586908831188) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33994919756250000000 : Int) * (1 : Int) * (237835325396727207797 : Int) = (8498729939062500000 : Int) * 237835325396727207797 * 4 := rfl
  have hBridge22 : (q11EdgeS003G003082P05AtanReduced * ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8498729939062500000) (237835325396727207797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 237835325396727207797 + (8498729939062500000 : Int) * 1) * (237835325396727207797 : Int) = (246334055335789707797 : Int) * 1 * 237835325396727207797 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P05AtanReduced * ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (246334055335789707797) (237835325396727207797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951341301586908831188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (237835325396727207797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (985336221343158831188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246334055335789707797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-101855646371727207797 : Int) * 237835325396727207797 * (985336221343158831188 : Int) = (-101855646371727207797 : Int) * 951341301586908831188 * (246334055335789707797 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P05AtanReduced - ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P05AtanReduced * ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-101855646371727207797) (985336221343158831188) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P05AtanRatio = N3.frac (-101855646371727207797) (985336221343158831188) := rfl
  have hInt35 : (985336221343158831188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (985336221343158831188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-101855646371727207797 : Int) * 985336221343158831188 = (-101855646371727207797 : Int) * 985336221343158831188 := rfl
  have hBridge38 : ((q11EdgeS003G003082P05AtanReduced - ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P05AtanReduced * ((q11EdgeS003G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P05AtanDown_exact : rdn q11EdgeS003G003082P05AtanRatio = q11EdgeS003G003082P05AtanDown := by
  have hBridge1 : q11EdgeS003G003082P05AtanRatio = N3.frac (-101855646371727207797) (985336221343158831188) := rfl
  have hInt2 : 0 < (985336221343158831188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113658125130 : Int) * 985336221343158831188 ≤ (-101855646371727207797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187712475123381584968 rfl
  have hInt4 : (-101855646371727207797 : Int) * 1099511627776 < ((-113658125130 : Int)+1) * 985336221343158831188 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797623746219777246219 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P05AtanRatio) = N3.frac (-113658125130) 1099511627776 := root129_rdn_cert (-113658125130 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113658125130 : Int) * 549755813888 = (-56829062565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P05AtanRatio) = q11EdgeS003G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P05AtanUp_exact : rup q11EdgeS003G003082P05AtanRatio = q11EdgeS003G003082P05AtanUp := by
  have hBridge1 : q11EdgeS003G003082P05AtanRatio = N3.frac (-101855646371727207797) (985336221343158831188) := rfl
  have hInt2 : 0 < (985336221343158831188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113658125129 : Int)-1) * 985336221343158831188 < (-101855646371727207797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187712475123381584967 rfl
  have hInt4 : (-101855646371727207797 : Int) * 1099511627776 ≤ (-113658125129 : Int) * 985336221343158831188 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797623746219777246220 rfl
  have hBridge5 : (rup q11EdgeS003G003082P05AtanRatio) = N3.frac (-113658125129) 1099511627776 := root129_rup_cert (-113658125129 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P05AtanUp = N3.frac (-113658125129) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113658125129 : Int) * 1099511627776 = (-113658125129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P05AtanRatio) = q11EdgeS003G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P05AtanH0 : Rat := ((17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043 : Rat) / (7 * 2 ^ 390))
def q11EdgeS003G003082P05AtanH1 : Rat := ((58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967 : Rat) / (21 * 2 ^ 312))
def q11EdgeS003G003082P05AtanH2 : Rat := ((191786055112987875179971676788275684910812157598484872222247547064191663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS003G003082P05AtanH3 : Rat := ((90591324571696068479565253643173438621269613861 : Rat) / (7 * 2 ^ 156))
def q11EdgeS003G003082P05AtanH4 : Rat := ((299589102070189097366269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P05AtanP1 : Rat := ((3229542352016684379225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082P05AtanP2 : Rat := ((10429943803469457722648211242910123611600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082P05AtanP3 : Rat := ((33683945242458595391478391109370571560864038042097571436747015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082P05AtanP4 : Rat := ((108783727743530938139430797757404787728918763637669721650679158466845465309074500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082P05AtanP5 : Rat := ((351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082P05AtanP6 : Rat := ((1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082P05AtanH6_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 6 0 = q11EdgeS003G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P05AtanH5_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 5 1 = q11EdgeS003G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3229542352016684379225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH6)) = q11EdgeS003G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 5 0 q11EdgeS003G003082P05AtanH6 q11EdgeS003G003082P05AtanH5 q11EdgeS003G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f55b7a826c1742d1 : q11EdgeS003G003082P05AtanH4 = N3.frac (299589102070189097366269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanH4_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 4 2 = q11EdgeS003G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH4 = N3.frac (299589102070189097366269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f55b7a826c1742d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3229542352016684379225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-293594759274244034475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH5) = N3.frac (-293594759274244034475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-293594759274244034475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299589102070189097366269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH5)) = N3.frac (299589102070189097366269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299589102070189097366269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299589102070189097366269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH5)) = q11EdgeS003G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 4 1 q11EdgeS003G003082P05AtanH5 q11EdgeS003G003082P05AtanH4 q11EdgeS003G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1755069c73a1f373 : q11EdgeS003G003082P05AtanH3 = N3.frac (90591324571696068479565253643173438621269613861) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanH3_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 3 3 = q11EdgeS003G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH3 = N3.frac (90591324571696068479565253643173438621269613861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1755069c73a1f373
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH4 = N3.frac (299589102070189097366269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f55b7a826c1742d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3229542352016684379225 : Int) * (299589102070189097366269 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-107503965926480558309292628799178586746595725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH4) = N3.frac (-107503965926480558309292628799178586746595725) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-107503965926480558309292628799178586746595725 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90591324571696068479565253643173438621269613861 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH4)) = N3.frac (90591324571696068479565253643173438621269613861) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90591324571696068479565253643173438621269613861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90591324571696068479565253643173438621269613861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH4)) = q11EdgeS003G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 3 2 q11EdgeS003G003082P05AtanH4 q11EdgeS003G003082P05AtanH3 q11EdgeS003G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bfb8f58f1593f4c2 : q11EdgeS003G003082P05AtanH2 = N3.frac (191786055112987875179971676788275684910812157598484872222247547064191663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanH2_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 2 4 = q11EdgeS003G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH2 = N3.frac (191786055112987875179971676788275684910812157598484872222247547064191663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfb8f58f1593f4c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH3 = N3.frac (90591324571696068479565253643173438621269613861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1755069c73a1f373
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3229542352016684379225 : Int) * (90591324571696068479565253643173438621269613861 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-292568519429582173640297471096205551563778724457190264460626240437725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH3) = N3.frac (-292568519429582173640297471096205551563778724457190264460626240437725) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-292568519429582173640297471096205551563778724457190264460626240437725 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (191786055112987875179971676788275684910812157598484872222247547064191663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH3)) = N3.frac (191786055112987875179971676788275684910812157598484872222247547064191663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (191786055112987875179971676788275684910812157598484872222247547064191663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (191786055112987875179971676788275684910812157598484872222247547064191663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH3)) = q11EdgeS003G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 2 3 q11EdgeS003G003082P05AtanH3 q11EdgeS003G003082P05AtanH2 q11EdgeS003G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31b4e3276506ba59 : q11EdgeS003G003082P05AtanH1 = N3.frac (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanH1_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 1 5 = q11EdgeS003G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH1 = N3.frac (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31b4e3276506ba59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH2 = N3.frac (191786055112987875179971676788275684910812157598484872222247547064191663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfb8f58f1593f4c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3229542352016684379225 : Int) * (191786055112987875179971676788275684910812157598484872222247547064191663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-123876237502720063885955998456104254810313985448340821242634079353100376972171277024715080235 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH2) = N3.frac (-123876237502720063885955998456104254810313985448340821242634079353100376972171277024715080235) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-123876237502720063885955998456104254810313985448340821242634079353100376972171277024715080235 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH2)) = N3.frac (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH2)) = q11EdgeS003G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 1 4 q11EdgeS003G003082P05AtanH2 q11EdgeS003G003082P05AtanH1 q11EdgeS003G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29107faa26b8c371 : q11EdgeS003G003082P05AtanH0 = N3.frac (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanH0_exact : hsum (-q11EdgeS003G003082P05AtanDown ^ 2) 0 6 = q11EdgeS003G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge8 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (-3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P05AtanH0 = N3.frac (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29107faa26b8c371
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P05AtanH1 = N3.frac (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31b4e3276506ba59
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3229542352016684379225 : Int) * (58034266800954224873831006782705377869236759826844701714511516725829519495897876208616224323967 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-62474707500639162986240346925069067754196612490621473092027759532136574458165183846182791589040217816497578228128525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH1) = N3.frac (-62474707500639162986240346925069067754196612490621473092027759532136574458165183846182791589040217816497578228128525) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-62474707500639162986240346925069067754196612490621473092027759532136574458165183846182791589040217816497578228128525 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH1)) = N3.frac (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P05AtanDown ^ 2)) * q11EdgeS003G003082P05AtanH1)) = q11EdgeS003G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P05AtanDown ^ 2) 0 5 q11EdgeS003G003082P05AtanH1 q11EdgeS003G003082P05AtanH0 q11EdgeS003G003082P05AtanH1_exact hBridge33
theorem q11EdgeS003G003082P05AtanP0_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90d7333122cece7f : q11EdgeS003G003082P05AtanP1 = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP1_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP1 = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90d7333122cece7f
  have hBridge2 : q11EdgeS003G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP0 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3229542352016684379225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3229542352016684379225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP0 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 0 q11EdgeS003G003082P05AtanP0 q11EdgeS003G003082P05AtanP1 q11EdgeS003G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1cf7ad7dad98874 : q11EdgeS003G003082P05AtanP2 = N3.frac (10429943803469457722648211242910123611600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP2_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP2 = N3.frac (10429943803469457722648211242910123611600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1cf7ad7dad98874
  have hBridge2 : q11EdgeS003G003082P05AtanP1 = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90d7333122cece7f
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3229542352016684379225 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10429943803469457722648211242910123611600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP1 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (10429943803469457722648211242910123611600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10429943803469457722648211242910123611600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10429943803469457722648211242910123611600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP1 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 1 q11EdgeS003G003082P05AtanP1 q11EdgeS003G003082P05AtanP2 q11EdgeS003G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2797e3895899e826 : q11EdgeS003G003082P05AtanP3 = N3.frac (33683945242458595391478391109370571560864038042097571436747015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP3_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP3 = N3.frac (33683945242458595391478391109370571560864038042097571436747015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2797e3895899e826
  have hBridge2 : q11EdgeS003G003082P05AtanP2 = N3.frac (10429943803469457722648211242910123611600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1cf7ad7dad98874
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10429943803469457722648211242910123611600625 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33683945242458595391478391109370571560864038042097571436747015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP2 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (33683945242458595391478391109370571560864038042097571436747015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33683945242458595391478391109370571560864038042097571436747015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33683945242458595391478391109370571560864038042097571436747015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP2 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 2 q11EdgeS003G003082P05AtanP2 q11EdgeS003G003082P05AtanP3 q11EdgeS003G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23ef340ce682d415 : q11EdgeS003G003082P05AtanP4 = N3.frac (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP4_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP4 = N3.frac (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23ef340ce682d415
  have hBridge2 : q11EdgeS003G003082P05AtanP3 = N3.frac (33683945242458595391478391109370571560864038042097571436747015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2797e3895899e826
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33683945242458595391478391109370571560864038042097571436747015625 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP3 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP3 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 3 q11EdgeS003G003082P05AtanP3 q11EdgeS003G003082P05AtanP4 q11EdgeS003G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b6afce4cfbb7da6 : q11EdgeS003G003082P05AtanP5 = N3.frac (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP5_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP5 = N3.frac (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b6afce4cfbb7da6
  have hBridge2 : q11EdgeS003G003082P05AtanP4 = N3.frac (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23ef340ce682d415
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108783727743530938139430797757404787728918763637669721650679158466845465309074500390625 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP4 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP4 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 4 q11EdgeS003G003082P05AtanP4 q11EdgeS003G003082P05AtanP5 q11EdgeS003G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16e86c1a3efe186f : q11EdgeS003G003082P05AtanP6 = N3.frac (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanP6_exact : (q11EdgeS003G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P05AtanP6 = N3.frac (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16e86c1a3efe186f
  have hBridge2 : q11EdgeS003G003082P05AtanP5 = N3.frac (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b6afce4cfbb7da6
  have hBridge3 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56829062565 : Int) * (-56829062565 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229542352016684379225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P05AtanDown ^ 2) = (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanDown) := pow_two q11EdgeS003G003082P05AtanDown
  have hBridge10 : (q11EdgeS003G003082P05AtanDown ^ 2) = N3.frac (3229542352016684379225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351321655957985547710766066243123662933541863365631855810668713963716942113467588267452162048294598134765625 : Int) * (3229542352016684379225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P05AtanP5 * (q11EdgeS003G003082P05AtanDown ^ 2)) = N3.frac (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P05AtanP5 * (q11EdgeS003G003082P05AtanDown ^ 2)) = q11EdgeS003G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P05AtanDown ^ 2) 5 q11EdgeS003G003082P05AtanP5 q11EdgeS003G003082P05AtanP6 q11EdgeS003G003082P05AtanP5_exact hBridge19
def q11EdgeS003G003082P05AtanSeries : QI := ⟨((-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115 : Rat) / (91 * 2 ^ 507)), ((-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS003G003082P05AtanShifted : QI := ⟨((2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753 : Rat) / (43392181396484375 * 2 ^ 507)), ((2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS003G003082P05AtanPositive : QI := ⟨((25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Rat) / (43392181396484375 * 2 ^ 507)), ((25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS003G003082P05AtanValue : QI := ⟨((1571007801233 : Rat) / 1099511627776), ((1571007801235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_898087d9aede8542 : q11EdgeS003G003082P05AtanSeries.lo = N3.frac (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c70047fee667dd4a : q11EdgeS003G003082P05AtanSeries.hi = N3.frac (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanSeries_exact : atser q11EdgeS003G003082P05AtanRatio = q11EdgeS003G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P05AtanRatio q11EdgeS003G003082P05AtanDown q11EdgeS003G003082P05AtanUp q11EdgeS003G003082P05AtanH0 q11EdgeS003G003082P05AtanP6 q11EdgeS003G003082P05AtanSeries
    q11EdgeS003G003082P05AtanDown_exact q11EdgeS003G003082P05AtanUp_exact q11EdgeS003G003082P05AtanH0_exact q11EdgeS003G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05AtanDown = N3.frac (-56829062565) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P05AtanUp = N3.frac (-113658125129) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P05AtanH0 = N3.frac (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29107faa26b8c371
  have hBridge7 : q11EdgeS003G003082P05AtanP6 = N3.frac (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_16e86c1a3efe186f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56829062565 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56829062564 rfl
  have hBridge11 : q11EdgeS003G003082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-56829062565 : Int) * (17589624068484087524114769617939269916921526580677898634148807685569946779172585170067408490599401989264871761429325043 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (-999601846682712054614854188858431916479155786248654821592770637483407353197319081562551922379685629999518855686968866694368315295 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) = N3.frac (-999601846682712054614854188858431916479155786248654821592770637483407353197319081562551922379685629999518855686968866694368315295) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G003082P05AtanDown) = N3.frac (56829062565) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56829062565) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56829062565 : Int) * (1134608167096949042673793668841681149881707755345259628001717241901283372519989672241813526691334806645205689371049407343994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) = N3.frac (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat)) = N3.frac (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-999601846682712054614854188858431916479155786248654821592770637483407353197319081562551922379685629999518855686968866694368315295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) - (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat))) = N3.frac (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-999601846682712054614854188858431916479155786248654821592770637483407353197319081562551922379685629999518855686968866694368315295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (64478718514712491566725875292504789146408712377561472575878215067447272330732694796983864717405163170202571878561322269658013494571533203125 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-3927444565814430974910747382155669632701828404917883744556434895116994093850448014925477250030074951037529514389251443470074034809450286208761880460804365 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) + (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat))) = N3.frac (-3927444565814430974910747382155669632701828404917883744556434895116994093850448014925477250030074951037529514389251443470074034809450286208761880460804365) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113658125129 : Int) * 549755813888 - (-56829062565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G003082P05AtanUp - q11EdgeS003G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-3927444565814430974910747382155669632701828404917883744556434895116994093850448014925477250030074951037529514389251443470074034809450286208761880460804365 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 507 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917 : Int) * ((91 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) + (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P05AtanUp - q11EdgeS003G003082P05AtanDown)) = N3.frac (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G003082P05AtanSeries.lo = N3.frac (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_898087d9aede8542
  have hBridge53 : q11EdgeS003G003082P05AtanSeries.hi = N3.frac (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c70047fee667dd4a
  have hInt54 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) - (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat))) = q11EdgeS003G003082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G003082P05AtanDown * q11EdgeS003G003082P05AtanH0) + (((-q11EdgeS003G003082P05AtanDown) * q11EdgeS003G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P05AtanUp - q11EdgeS003G003082P05AtanDown)) = q11EdgeS003G003082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a36d6344fcad2be5 : q11EdgeS003G003082P05AtanShifted.lo = N3.frac (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a242a0618d75caa0 : q11EdgeS003G003082P05AtanShifted.hi = N3.frac (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanShifted_exact : atanS q11EdgeS003G003082P05AtanReduced = q11EdgeS003G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P05AtanReduced q11EdgeS003G003082P05AtanRatio q11EdgeS003G003082P05AtanIndex q11EdgeS003G003082P05AtanSeries q11EdgeS003G003082P05AtanShifted
    q11EdgeS003G003082P05AtanIndex_exact q11EdgeS003G003082P05AtanRatio_exact q11EdgeS003G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082P05AtanSeries.lo = N3.frac (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_898087d9aede8542
  have hBridge9 : q11EdgeS003G003082P05AtanSeries.hi = N3.frac (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c70047fee667dd4a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (-3927444565815333676969953357037603794955923471965933466529720755733056388861392276738107507757232725143573186673634279476373893321225498397685881925648115 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753 : Int) * 1000000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G003082P05AtanSeries.lo) = N3.frac (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (-3927444565779753348192149323921328159568139667878928369680639927498807657897578284916615107521414324160237306213525826925634581356876340189863536471195917 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551 : Int) * 1000000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G003082P05AtanSeries.hi) = N3.frac (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082P05AtanShifted.lo = N3.frac (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a36d6344fcad2be5
  have hBridge21 : q11EdgeS003G003082P05AtanShifted.hi = N3.frac (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a242a0618d75caa0
  have hInt22 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G003082P05AtanSeries.lo) = q11EdgeS003G003082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G003082P05AtanSeries.hi) = q11EdgeS003G003082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2885d9527d1464a : q11EdgeS003G003082P05AtanPositive.lo = N3.frac (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8925609977f7d64 : q11EdgeS003G003082P05AtanPositive.hi = N3.frac (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P05AtanPositive_exact : atanP q11EdgeS003G003082P05AtanMagnitude = q11EdgeS003G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P05AtanMagnitude q11EdgeS003G003082P05AtanReduced q11EdgeS003G003082P05AtanShifted q11EdgeS003G003082P05AtanPositive
    q11EdgeS003G003082P05AtanReduced_exact q11EdgeS003G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05AtanMagnitude = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt7 : (1 : Int) * 33994919756250000000 < (237835325396727207797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203840405640477207796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P05AtanShifted.lo = N3.frac (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a36d6344fcad2be5
  have hBridge24 : q11EdgeS003G003082P05AtanShifted.hi = N3.frac (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a242a0618d75caa0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (2581221138681567857636462993136944795120772599311340966692943980163430900289090193470472386009532089681804408483190559376596831745262927209566763352055560299869986449551 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P05AtanShifted.hi) = N3.frac (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (2581221138664601834737759923107769915859941209281290285245380941652694449950909295026935659459972639811744183696941057291995253911236210203811781994984091891013431760753 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P05AtanShifted.lo) = N3.frac (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P05AtanPositive.lo = N3.frac (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2885d9527d1464a
  have hBridge46 : q11EdgeS003G003082P05AtanPositive.hi = N3.frac (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8925609977f7d64
  have hInt47 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P05AtanShifted.hi) = q11EdgeS003G003082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P05AtanShifted.lo) = q11EdgeS003G003082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P05AtanValue_exact : atanI q11EdgeS003G003082P05AtanArgument = q11EdgeS003G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P05AtanArgument q11EdgeS003G003082P05AtanMagnitude q11EdgeS003G003082P05AtanPositive q11EdgeS003G003082P05AtanValue
    q11EdgeS003G003082P05AtanMagnitude_exact q11EdgeS003G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05AtanArgument = N3.frac (237835325396727207797) (33994919756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt7 : (0 : Int) * 33994919756250000000 ≤ (237835325396727207797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237835325396727207797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P05AtanPositive.lo = N3.frac (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2885d9527d1464a
  have hBridge10 : q11EdgeS003G003082P05AtanPositive.hi = N3.frac (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8925609977f7d64
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1571007801233 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17473304611490963805245244611552272041788698883021880659115833181505105009167830920318652974943483407919067850879691920852644654152996531460758305369379312747786948050944 rfl
  have hInt13 : (25977526713941953648899808693289574372297345118309109827735449237502260627025932164642648505152931599315932760567981678641066638232508063220988511045502717970486063961969 : Int) * 1099511627776 < ((1571007801233 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707758945549374950321177654763128522891136699858911323487896951353059997718484051262009769298293832115764195971380250890444356203178442163075679654620687252213051949055 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P05AtanPositive.lo) = N3.frac (1571007801233) 1099511627776 := root129_rdn_cert (1571007801233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1571007801235 : Int)-1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) < (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17946580608639981468247091101618332442751710857772147107911039173299793298426235733952569011919163977796665823607840151678192912488278014846982372844888305433876273037311 rfl
  have hInt17 : (25977526713958919671889417081103950945336008619670737512006411453927401037277131713750476056736922624043896299075440066925842376300790141085458937454355061247461788575887 : Int) * 1099511627776 ≤ (1571007801235 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234482948400357287319331164697068121928124725108644874692690959558371708460079237628093732322613262238166223243232020064896097867896958776851612179111694566123726962688 rfl
  have hBridge18 : (rup q11EdgeS003G003082P05AtanPositive.hi) = N3.frac (1571007801235) 1099511627776 := root129_rup_cert (1571007801235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P05AtanValue.lo = N3.frac (1571007801233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082P05AtanValue.hi = N3.frac (1571007801235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1571007801233 : Int) * 1099511627776 = (1571007801233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P05AtanPositive.lo) = q11EdgeS003G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1571007801235 : Int) * 1099511627776 = (1571007801235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P05AtanPositive.hi) = q11EdgeS003G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P05 : EV := ⟨⟨((-621202742865 : Rat) / 1099511627776), ((-310601371431 : Rat) / 549755813888)⟩, ⟨((57895814633 : Rat) / 137438953472), ((463166517065 : Rat) / 1099511627776)⟩, ⟨((1571007801233 : Rat) / 1099511627776), ((1571007801235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082P05AtU_exact : edge q11EdgeS003G003082P05U q11EdgeS003G003082Y = q11EdgeS003G003082P05 := by
  refine q11Edge082_exact q11EdgeS003G003082P05U q11EdgeS003G003082Y q11EdgeS003G003082P05LogArgument q11EdgeS003G003082P05AtanArgument q11EdgeS003G003082P05LogValue q11EdgeS003G003082P05AtanValue q11EdgeS003G003082P05
    q11EdgeS003G003082P05LogArgument_exact q11EdgeS003G003082P05AtanArgument_exact q11EdgeS003G003082P05LogValue_exact q11EdgeS003G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P05U = N3.frac (237835325396727207797) (157660382952860702500) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (157660382952860702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157660382952860702499 rfl
  have hInt18 : (0 : Int) * 157660382952860702500 ≤ (237835325396727207797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237835325396727207797 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P05LogValue.lo = N3.frac (57895814633) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G003082P05LogValue.hi = N3.frac (463166517065) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (57895814633 : Int) * (137438953472 : Int) = (57895814633 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) = N3.frac (57895814633) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (463166517065 : Int) * (1099511627776 : Int) = (463166517065 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) = N3.frac (463166517065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P05AtanValue.lo = N3.frac (1571007801233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082P05AtanValue.hi = N3.frac (1571007801235) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((57895814633 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79543138839 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79543138839) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21668678037035924060194734080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237835325396727207797 : Int) * (-79543138839 : Int) * (21668678037035924060194734080000 : Int) = (-18918168308850615046005574327683 : Int) * 157660382952860702500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-18918168308850615046005574327683) (21668678037035924060194734080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1571007801233 : Int) * (2166867803703592406019473408 : Int) = (667578551741982310118203125 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.lo) = N3.frac (667578551741982310118203125) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21668678037035924060194734080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21668678037035924060194734080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18918168308850615046005574327683 : Int) * 2166867803703592406019473408 + (667578551741982310118203125 : Int) * 21668678037035924060194734080000) * (21668678037035924060194734080000 : Int) = (-12242382791430791944823543077683 : Int) * 21668678037035924060194734080000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.lo)) = N3.frac (-12242382791430791944823543077683) (21668678037035924060194734080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((463166517065 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636345110711 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-636345110711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (237835325396727207797 : Int) * (-636345110711 : Int) * (173349424296287392481557872640000 : Int) = (-151345346470567085042647867413667 : Int) * 157660382952860702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151345346470567085042647867413667) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1571007801235 : Int) * (2166867803703592406019473408 : Int) = (667578551742832183112109375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.hi) = N3.frac (667578551742832183112109375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151345346470567085042647867413667 : Int) * 2166867803703592406019473408 + (667578551742832183112109375 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (-97939062331140510393679117413667 : Int) * 173349424296287392481557872640000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.hi)) = N3.frac (-97939062331140510393679117413667) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21668678037035924060194734080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-621202742865 : Int) * 21668678037035924060194734080000 ≤ (-12242382791430791944823543077683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339325431093550094400190676992 rfl
  have hInt80 : (-12242382791430791944823543077683 : Int) * 1099511627776 < ((-621202742865 : Int)+1) * 21668678037035924060194734080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19329352605942373965794543403007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.lo))) = N3.frac (-621202742865) 1099511627776 := root129_rdn_cert (-621202742865 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-621202742862 : Int)-1) * 173349424296287392481557872640000 < (-97939062331140510393679117413667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8274079740381658319192649105407 rfl
  have hInt84 : (-97939062331140510393679117413667 : Int) * 1099511627776 ≤ (-621202742862 : Int) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165075344555905734162365223534592 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.hi))) = N3.frac (-621202742862) 1099511627776 := root129_rup_cert (-621202742862 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P05.g.lo = N3.frac (-621202742865) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-621202742865 : Int) * 1099511627776 = (-621202742865 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.lo))) = q11EdgeS003G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P05.g.hi = N3.frac (-310601371431) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-621202742862 : Int) * 549755813888 = (-310601371431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P05AtanValue.hi))) = q11EdgeS003G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P05.l.lo = N3.frac (57895814633) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (57895814633 : Int) * 137438953472 = (57895814633 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.lo) = q11EdgeS003G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P05.l.hi = N3.frac (463166517065) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (463166517065 : Int) * 1099511627776 = (463166517065 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P05LogValue.hi) = q11EdgeS003G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P05.a.lo = N3.frac (1571007801233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1571007801233 : Int) * 1099511627776 = (1571007801233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082P05AtanValue.lo = q11EdgeS003G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P05.a.hi = N3.frac (1571007801235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1571007801235 : Int) * 1099511627776 = (1571007801235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082P05AtanValue.hi = q11EdgeS003G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P05_exact : edge (q11EdgeS003G003082X - pinnedEdge 5) q11EdgeS003G003082Y = q11EdgeS003G003082P05 := by
  rw [q11EdgeS003G003082P05U_exact]
  exact q11EdgeS003G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
