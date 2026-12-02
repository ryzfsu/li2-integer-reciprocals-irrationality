/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082P03U : Rat := ((86574281216095336239 : Rat) / 53219451475625211250)
def q11EdgeS004G000082P03LogArgument : Rat := ((8339262442249866287192782662246466665121 : Rat) / 2832310015366426475187389076607126562500)
def q11EdgeS004G000082P03AtanArgument : Rat := ((86574281216095336239 : Rat) / 29054367557500000000)
theorem q11EdgeS004G000082P03U_exact : q11EdgeS004G000082X - pinnedEdge 3 = q11EdgeS004G000082P03U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (20 : Int) * 212877805902500845000) * (53219451475625211250 : Int) = (86574281216095336239 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 3) = N3.frac (86574281216095336239) (53219451475625211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P03U = N3.frac (86574281216095336239) (53219451475625211250) := rfl
  have hInt9 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86574281216095336239 : Int) * 53219451475625211250 = (86574281216095336239 : Int) * 53219451475625211250 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 3) = q11EdgeS004G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P03LogArgument_exact : q11EdgeS004G000082P03U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P03LogArgument := by
  have hBridge1 : q11EdgeS004G000082P03U = N3.frac (86574281216095336239) (53219451475625211250) := rfl
  have hInt2 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86574281216095336239 : Int) * (86574281216095336239 : Int) * (2832310015366426475187389076607126562500 : Int) = (7495106168083557771386532662246466665121 : Int) * 53219451475625211250 * 53219451475625211250 := rfl
  have hBridge6 : (q11EdgeS004G000082P03U * q11EdgeS004G000082P03U) = N3.frac (7495106168083557771386532662246466665121) (2832310015366426475187389076607126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03U ^ 2) = (q11EdgeS004G000082P03U * q11EdgeS004G000082P03U) := pow_two q11EdgeS004G000082P03U
  have hBridge8 : (q11EdgeS004G000082P03U ^ 2) = N3.frac (7495106168083557771386532662246466665121) (2832310015366426475187389076607126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7495106168083557771386532662246466665121 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 2832310015366426475187389076607126562500) * (2832310015366426475187389076607126562500 : Int) = (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P03U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P03LogArgument = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := rfl
  have hInt23 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 = (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 := rfl
  have hBridge26 : ((q11EdgeS004G000082P03U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P03AtanArgument_exact : q11EdgeS004G000082P03U / q11EdgeS004G000082Y = q11EdgeS004G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P03U = N3.frac (86574281216095336239) (53219451475625211250) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86574281216095336239 : Int) * 42575561180500169 * (29054367557500000000 : Int) = (86574281216095336239 : Int) * 53219451475625211250 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P03U / q11EdgeS004G000082Y) = N3.frac (86574281216095336239) (29054367557500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P03AtanArgument = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hInt10 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86574281216095336239 : Int) * 29054367557500000000 = (86574281216095336239 : Int) * 29054367557500000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P03U / q11EdgeS004G000082Y) = q11EdgeS004G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P03LogK : Int := 2
def q11EdgeS004G000082P03LogDown : Rat := ((809331956299 : Rat) / 1099511627776)
def q11EdgeS004G000082P03LogUp : Rat := ((202332989075 : Rat) / 274877906944)
def q11EdgeS004G000082P03LogY : Rat := ((-290179671477 : Rat) / 1908843584075)
theorem q11EdgeS004G000082P03LogK_exact : logRed q11EdgeS004G000082P03LogArgument = q11EdgeS004G000082P03LogK := by
  have hBridge1 : q11EdgeS004G000082P03LogArgument = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := rfl
  have hInt2 : (2832310015366426475187389076607126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-797276800669869892061684963125305806219 : Int) * 8339262442249866287192782662246466665121 + (2347447999629804624249399930421727544843 : Int) * 2832310015366426475187389076607126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P03LogArgument.num = (8339262442249866287192782662246466665121 : Int) ∧ q11EdgeS004G000082P03LogArgument.den = (2832310015366426475187389076607126562500 : Nat) := N3.canonical hInt2 (-797276800669869892061684963125305806219) (2347447999629804624249399930421727544843) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8339262442249866287192782662246466665121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8339262442249866287192782662246466665121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8339262442249866287192782662246466665121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2832310015366426475187389076607126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2832310015366426475187389076607126562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2832310015366426475187389076607126562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5664620030732852950374778153214253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8339262442249866287192782662246466665121 : Int) * 1 * (5664620030732852950374778153214253125000 : Int) = (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P03LogArgument / pow2z (1 : Int)) = N3.frac (8339262442249866287192782662246466665121) (5664620030732852950374778153214253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5664620030732852950374778153214253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5664620030732852950374778153214253124999 rfl
  have hInt41 : (4 : Int) * 5664620030732852950374778153214253125000 < (8339262442249866287192782662246466665121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2359307203818187060079235373882387495362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8339262442249866287192782662246466665121 : Int) - (Nat.log2 2832310015366426475187389076607126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G000082P03LogDown_exact : rdn (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK) = q11EdgeS004G000082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogArgument = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := rfl
  have hInt10 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8339262442249866287192782662246466665121 : Int) * 1 * (11329240061465705900749556306428506250000 : Int) = (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK) = N3.frac (8339262442249866287192782662246466665121) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11329240061465705900749556306428506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809331956299 : Int) * 11329240061465705900749556306428506250000 ≤ (8339262442249866287192782662246466665121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368915197055630547567710778864625250896 rfl
  have hInt18 : (8339262442249866287192782662246466665121 : Int) * 1099511627776 < ((809331956299 : Int)+1) * 11329240061465705900749556306428506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8960324864410075353181845527563880999103 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK)) = N3.frac (809331956299) 1099511627776 := root129_rdn_cert (809331956299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P03LogDown = N3.frac (809331956299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809331956299 : Int) * 1099511627776 = (809331956299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK)) = q11EdgeS004G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P03LogUp_exact : rup (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK) = q11EdgeS004G000082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogArgument = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := rfl
  have hInt10 : (2832310015366426475187389076607126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8339262442249866287192782662246466665121 : Int) * 1 * (11329240061465705900749556306428506250000 : Int) = (8339262442249866287192782662246466665121 : Int) * 2832310015366426475187389076607126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK) = N3.frac (8339262442249866287192782662246466665121) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11329240061465705900749556306428506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809331956300 : Int)-1) * 11329240061465705900749556306428506250000 < (8339262442249866287192782662246466665121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368915197055630547567710778864625250895 rfl
  have hInt18 : (8339262442249866287192782662246466665121 : Int) * 1099511627776 ≤ (809331956300 : Int) * 11329240061465705900749556306428506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8960324864410075353181845527563880999104 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK)) = N3.frac (809331956300) 1099511627776 := root129_rup_cert (809331956300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P03LogUp = N3.frac (202332989075) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809331956300 : Int) * 274877906944 = (202332989075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P03LogArgument / pow2z q11EdgeS004G000082P03LogK)) = q11EdgeS004G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P03LogY_exact : logCoordinate q11EdgeS004G000082P03LogDown = q11EdgeS004G000082P03LogY := by
  have hBridge1 : q11EdgeS004G000082P03LogDown = N3.frac (809331956299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((809331956299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-290179671477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P03LogDown - (1 : Rat)) = N3.frac (-290179671477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((809331956299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1908843584075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P03LogDown + (1 : Rat)) = N3.frac (1908843584075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-290179671477 : Int) * 1099511627776 * (1908843584075 : Int) = (-290179671477 : Int) * 1099511627776 * (1908843584075 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P03LogDown - (1 : Rat)) / (q11EdgeS004G000082P03LogDown + (1 : Rat))) = N3.frac (-290179671477) (1908843584075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P03LogDown = ((q11EdgeS004G000082P03LogDown - (1 : Rat)) / (q11EdgeS004G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P03LogDown = N3.frac (-290179671477) (1908843584075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt23 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-290179671477 : Int) * 1908843584075 = (-290179671477 : Int) * 1908843584075 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P03LogDown = q11EdgeS004G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P03LogH0 : Rat := ((49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668 : Rat) / 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125)
def q11EdgeS004G000082P03LogH1 : Rat := ((13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901 : Rat) / 40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375)
def q11EdgeS004G000082P03LogH2 : Rat := ((757499310788594738426873674397731938853249661096114120361022111397881082848 : Rat) / 3724884240132400928650702493818734786732350138469337936780437479954345703125)
def q11EdgeS004G000082P03LogH3 : Rat := ((148715343830346071533072358900938383111834149354887 : Rat) / 1022285251819539178733561894098954514786878436328125)
def q11EdgeS004G000082P03LogH4 : Rat := ((40838360288753704355915636 : Rat) / 360724699017964867766956875)
def q11EdgeS004G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P03LogP1 : Rat := ((84204241738499647361529 : Rat) / 3643683828464291593605625)
def q11EdgeS004G000082P03LogP2 : Rat := ((7090354326755686115072133242080686891229217841 : Rat) / 13276431841812197126409894728557850841388031640625)
def q11EdgeS004G000082P03LogP3 : Rat := ((597037909741752711731253200521501724744071918891557103763810023838889 : Rat) / 48375120001719492579879253166477075152368183616484908269875811427978515625)
def q11EdgeS004G000082P03LogP4 : Rat := ((50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281 : Rat) / 176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625)
def q11EdgeS004G000082P03LogP5 : Rat := ((4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649 : Rat) / 642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625)
def q11EdgeS004G000082P03LogP6 : Rat := ((356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321 : Rat) / 2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625)
theorem q11EdgeS004G000082P03LogH6_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 6 0 = q11EdgeS004G000082P03LogH6 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P03LogH5_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 5 1 = q11EdgeS004G000082P03LogH5 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3643683828464291593605625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH6)) = q11EdgeS004G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 5 0 q11EdgeS004G000082P03LogH6 q11EdgeS004G000082P03LogH5 q11EdgeS004G000082P03LogH6_exact hBridge32
theorem q11EdgeS004G000082P03LogH4_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 4 2 = q11EdgeS004G000082P03LogH4 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH4 = N3.frac (40838360288753704355915636) (360724699017964867766956875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40080522113107207529661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (1 : Int) * (40080522113107207529661875 : Int) = (84204241738499647361529 : Int) * 3643683828464291593605625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH5) = N3.frac (84204241738499647361529) (40080522113107207529661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40080522113107207529661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360724699017964867766956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40080522113107207529661875 + (84204241738499647361529 : Int) * 9) * (360724699017964867766956875 : Int) = (40838360288753704355915636 : Int) * 9 * 40080522113107207529661875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH5)) = N3.frac (40838360288753704355915636) (360724699017964867766956875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360724699017964867766956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360724699017964867766956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40838360288753704355915636 : Int) * 360724699017964867766956875 = (40838360288753704355915636 : Int) * 360724699017964867766956875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH5)) = q11EdgeS004G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 4 1 q11EdgeS004G000082P03LogH5 q11EdgeS004G000082P03LogH4 q11EdgeS004G000082P03LogH5_exact hBridge32
theorem q11EdgeS004G000082P03LogH3_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 3 3 = q11EdgeS004G000082P03LogH3 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH3 = N3.frac (148715343830346071533072358900938383111834149354887) (1022285251819539178733561894098954514786878436328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH4 = N3.frac (40838360288753704355915636) (360724699017964867766956875) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (360724699017964867766956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146040750259934168390508842014136359255268348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (40838360288753704355915636 : Int) * (146040750259934168390508842014136359255268348046875 : Int) = (382084795773129020366216698114574836652257329716 : Int) * 3643683828464291593605625 * 360724699017964867766956875 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH4) = N3.frac (382084795773129020366216698114574836652257329716) (146040750259934168390508842014136359255268348046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146040750259934168390508842014136359255268348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1022285251819539178733561894098954514786878436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146040750259934168390508842014136359255268348046875 + (382084795773129020366216698114574836652257329716 : Int) * 7) * (1022285251819539178733561894098954514786878436328125 : Int) = (148715343830346071533072358900938383111834149354887 : Int) * 7 * 146040750259934168390508842014136359255268348046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH4)) = N3.frac (148715343830346071533072358900938383111834149354887) (1022285251819539178733561894098954514786878436328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1022285251819539178733561894098954514786878436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1022285251819539178733561894098954514786878436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148715343830346071533072358900938383111834149354887 : Int) * 1022285251819539178733561894098954514786878436328125 = (148715343830346071533072358900938383111834149354887 : Int) * 1022285251819539178733561894098954514786878436328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH4)) = q11EdgeS004G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 3 2 q11EdgeS004G000082P03LogH4 q11EdgeS004G000082P03LogH3 q11EdgeS004G000082P03LogH4_exact hBridge32
theorem q11EdgeS004G000082P03LogH2_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 2 4 = q11EdgeS004G000082P03LogH2 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH2 = N3.frac (757499310788594738426873674397731938853249661096114120361022111397881082848) (3724884240132400928650702493818734786732350138469337936780437479954345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH3 = N3.frac (148715343830346071533072358900938383111834149354887) (1022285251819539178733561894098954514786878436328125) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1022285251819539178733561894098954514786878436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (148715343830346071533072358900938383111834149354887 : Int) * (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) = (12522462762114552696733175633984981506779633402246533004934615407011942223 : Int) * 3643683828464291593605625 * 1022285251819539178733561894098954514786878436328125 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH3) = N3.frac (12522462762114552696733175633984981506779633402246533004934615407011942223) (3724884240132400928650702493818734786732350138469337936780437479954345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3724884240132400928650702493818734786732350138469337936780437479954345703125 + (12522462762114552696733175633984981506779633402246533004934615407011942223 : Int) * 5) * (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) = (757499310788594738426873674397731938853249661096114120361022111397881082848 : Int) * 5 * 3724884240132400928650702493818734786732350138469337936780437479954345703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH3)) = N3.frac (757499310788594738426873674397731938853249661096114120361022111397881082848) (3724884240132400928650702493818734786732350138469337936780437479954345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (757499310788594738426873674397731938853249661096114120361022111397881082848 : Int) * 3724884240132400928650702493818734786732350138469337936780437479954345703125 = (757499310788594738426873674397731938853249661096114120361022111397881082848 : Int) * 3724884240132400928650702493818734786732350138469337936780437479954345703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH3)) = q11EdgeS004G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 2 3 q11EdgeS004G000082P03LogH3 q11EdgeS004G000082P03LogH2 q11EdgeS004G000082P03LogH3_exact hBridge32
theorem q11EdgeS004G000082P03LogH1_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 1 5 = q11EdgeS004G000082P03LogH1 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH1 = N3.frac (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901) (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH2 = N3.frac (757499310788594738426873674397731938853249661096114120361022111397881082848) (3724884240132400928650702493818734786732350138469337936780437479954345703125) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3724884240132400928650702493818734786732350138469337936780437479954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (757499310788594738426873674397731938853249661096114120361022111397881082848 : Int) * (13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125 : Int) = (63784655082389705299806906039935561077643485171193607198408920559223409236003777510790304656954592 : Int) * 3643683828464291593605625 * 3724884240132400928650702493818734786732350138469337936780437479954345703125 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH2) = N3.frac (63784655082389705299806906039935561077643485171193607198408920559223409236003777510790304656954592) (13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125 + (63784655082389705299806906039935561077643485171193607198408920559223409236003777510790304656954592 : Int) * 3) * (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 : Int) = (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901 : Int) * 3 * 13572300468671930282384296513574693219675947889169736679752245477408339013565412745073961944580078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH2)) = N3.frac (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901) (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901 : Int) * 40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 = (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901 : Int) * 40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH2)) = q11EdgeS004G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 1 4 q11EdgeS004G000082P03LogH2 q11EdgeS004G000082P03LogH1 q11EdgeS004G000082P03LogH2_exact hBridge32
theorem q11EdgeS004G000082P03LogH0_exact : hsum (q11EdgeS004G000082P03LogY ^ 2) 0 6 = q11EdgeS004G000082P03LogH0 := by
  have hBridge1 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt2 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge6 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge8 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P03LogH0 = N3.frac (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668) (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P03LogH1 = N3.frac (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901) (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375) := rfl
  have hInt19 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84204241738499647361529 : Int) * (13763654433919099398283717231694499902908878344683317501347472239086009241273424077606332858550941901 : Int) * (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) = (386319361719632122030412356061410725338445063457472307225432852589951102577460755456551233976519858988704526141690807175543 : Int) * 3643683828464291593605625 * 40716901406015790847152889540724079659027843667509210039256736432225017040696238235221885833740234375 := rfl
  have hBridge23 : ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH1) = N3.frac (386319361719632122030412356061410725338445063457472307225432852589951102577460755456551233976519858988704526141690807175543) (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 + (386319361719632122030412356061410725338445063457472307225432852589951102577460755456551233976519858988704526141690807175543 : Int) * 1) * (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) = (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668 : Int) * 1 * 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH1)) = N3.frac (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668) (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668 : Int) * 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 = (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668 : Int) * 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P03LogY ^ 2) * q11EdgeS004G000082P03LogH1)) = q11EdgeS004G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 0 5 q11EdgeS004G000082P03LogH1 q11EdgeS004G000082P03LogH0 q11EdgeS004G000082P03LogH1_exact hBridge32
theorem q11EdgeS004G000082P03LogP0_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P03LogP0 := by
  have hBridge1 : q11EdgeS004G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P03LogP1_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P03LogP1 := by
  have hBridge1 : q11EdgeS004G000082P03LogP1 = N3.frac (84204241738499647361529) (3643683828464291593605625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (84204241738499647361529 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP0 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84204241738499647361529 : Int) * 3643683828464291593605625 = (84204241738499647361529 : Int) * 3643683828464291593605625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP0 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 0 q11EdgeS004G000082P03LogP0 q11EdgeS004G000082P03LogP1 q11EdgeS004G000082P03LogP0_exact hBridge19
theorem q11EdgeS004G000082P03LogP2_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P03LogP2 := by
  have hBridge1 : q11EdgeS004G000082P03LogP2 = N3.frac (7090354326755686115072133242080686891229217841) (13276431841812197126409894728557850841388031640625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP1 = N3.frac (84204241738499647361529) (3643683828464291593605625) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13276431841812197126409894728557850841388031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84204241738499647361529 : Int) * (84204241738499647361529 : Int) * (13276431841812197126409894728557850841388031640625 : Int) = (7090354326755686115072133242080686891229217841 : Int) * 3643683828464291593605625 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP1 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (7090354326755686115072133242080686891229217841) (13276431841812197126409894728557850841388031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13276431841812197126409894728557850841388031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13276431841812197126409894728557850841388031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7090354326755686115072133242080686891229217841 : Int) * 13276431841812197126409894728557850841388031640625 = (7090354326755686115072133242080686891229217841 : Int) * 13276431841812197126409894728557850841388031640625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP1 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 1 q11EdgeS004G000082P03LogP1 q11EdgeS004G000082P03LogP2 q11EdgeS004G000082P03LogP1_exact hBridge19
theorem q11EdgeS004G000082P03LogP3_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P03LogP3 := by
  have hBridge1 : q11EdgeS004G000082P03LogP3 = N3.frac (597037909741752711731253200521501724744071918891557103763810023838889) (48375120001719492579879253166477075152368183616484908269875811427978515625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP2 = N3.frac (7090354326755686115072133242080686891229217841) (13276431841812197126409894728557850841388031640625) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (13276431841812197126409894728557850841388031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48375120001719492579879253166477075152368183616484908269875811427978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7090354326755686115072133242080686891229217841 : Int) * (84204241738499647361529 : Int) * (48375120001719492579879253166477075152368183616484908269875811427978515625 : Int) = (597037909741752711731253200521501724744071918891557103763810023838889 : Int) * 13276431841812197126409894728557850841388031640625 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP2 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (597037909741752711731253200521501724744071918891557103763810023838889) (48375120001719492579879253166477075152368183616484908269875811427978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48375120001719492579879253166477075152368183616484908269875811427978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48375120001719492579879253166477075152368183616484908269875811427978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (597037909741752711731253200521501724744071918891557103763810023838889 : Int) * 48375120001719492579879253166477075152368183616484908269875811427978515625 = (597037909741752711731253200521501724744071918891557103763810023838889 : Int) * 48375120001719492579879253166477075152368183616484908269875811427978515625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP2 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 2 q11EdgeS004G000082P03LogP2 q11EdgeS004G000082P03LogP3 q11EdgeS004G000082P03LogP2_exact hBridge19
theorem q11EdgeS004G000082P03LogP4_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P03LogP4 := by
  have hBridge1 : q11EdgeS004G000082P03LogP4 = N3.frac (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281) (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP3 = N3.frac (597037909741752711731253200521501724744071918891557103763810023838889) (48375120001719492579879253166477075152368183616484908269875811427978515625) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (48375120001719492579879253166477075152368183616484908269875811427978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (597037909741752711731253200521501724744071918891557103763810023838889 : Int) * (84204241738499647361529 : Int) * (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 : Int) = (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281 : Int) * 48375120001719492579879253166477075152368183616484908269875811427978515625 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP3 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281) (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281 : Int) * 176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 = (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281 : Int) * 176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP3 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 3 q11EdgeS004G000082P03LogP3 q11EdgeS004G000082P03LogP4 q11EdgeS004G000082P03LogP3_exact hBridge19
theorem q11EdgeS004G000082P03LogP5_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P03LogP5 := by
  have hBridge1 : q11EdgeS004G000082P03LogP5 = N3.frac (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649) (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP4 = N3.frac (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281) (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50273124478943078906770728974583220484502973144403401719616995500407376674956585480632701281 : Int) * (84204241738499647361529 : Int) * (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 : Int) = (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649 : Int) * 176263642450284808862133720955515496359427894664542034801977213992316091085265100585376129150390625 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP4 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649) (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649 : Int) * 642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 = (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649 : Int) * 642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP4 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 4 q11EdgeS004G000082P03LogP4 q11EdgeS004G000082P03LogP5 q11EdgeS004G000082P03LogP4_exact hBridge19
theorem q11EdgeS004G000082P03LogP6_exact : (q11EdgeS004G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P03LogP6 := by
  have hBridge1 : q11EdgeS004G000082P03LogP6 = N3.frac (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321) (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625) := rfl
  have hBridge2 : q11EdgeS004G000082P03LogP5 = N3.frac (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649) (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625) := rfl
  have hBridge3 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hInt4 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge8 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge10 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge9.trans hBridge8
  have hInt11 : (642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4233210326574607141009454119812630003981520291248583595752711490271579916258671785266547410839287345902607668418649 : Int) * (84204241738499647361529 : Int) * (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 : Int) = (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321 : Int) * 642248983542314779493002546288330841536823801815867847499292497708182167412697194009335600124120892244739518070220947265625 * 3643683828464291593605625 := rfl
  have hBridge15 : (q11EdgeS004G000082P03LogP5 * (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321) (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321 : Int) * 2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 = (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321 : Int) * 2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 := rfl
  have hBridge19 : (q11EdgeS004G000082P03LogP5 * (q11EdgeS004G000082P03LogY ^ 2)) = q11EdgeS004G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03LogY ^ 2) 5 q11EdgeS004G000082P03LogP5 q11EdgeS004G000082P03LogP6 q11EdgeS004G000082P03LogP5_exact hBridge19
def q11EdgeS004G000082P03LogPositive : QI := ⟨((1187342967019 : Rat) / 1099511627776), ((593671483563 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082P03LogPositive_exact : logPos q11EdgeS004G000082P03LogArgument q11EdgeS004G000082P03LogK = q11EdgeS004G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P03LogArgument q11EdgeS004G000082P03LogK q11EdgeS004G000082P03LogDown q11EdgeS004G000082P03LogUp q11EdgeS004G000082P03LogY q11EdgeS004G000082P03LogH0 q11EdgeS004G000082P03LogP6 q11EdgeS004G000082P03LogPositive
    q11EdgeS004G000082P03LogDown_exact q11EdgeS004G000082P03LogUp_exact q11EdgeS004G000082P03LogY_exact q11EdgeS004G000082P03LogH0_exact q11EdgeS004G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03LogDown = N3.frac (809331956299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P03LogUp = N3.frac (202332989075) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G000082P03LogY = N3.frac (-290179671477) (1908843584075) := rfl
  have hBridge7 : q11EdgeS004G000082P03LogH0 = N3.frac (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668) (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125) := rfl
  have hBridge8 : q11EdgeS004G000082P03LogP6 = N3.frac (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321) (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (809331956299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809331956298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1908843584075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908843584074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-290179671477 : Int) * 1 < (0 : Int) * 1908843584075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290179671476 rfl
  have hBridge16 : q11EdgeS004G000082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082P03LogY) = N3.frac (290179671477) (1908843584075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-290179671477) (1908843584075))
  have hInt18 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-290179671477 : Int) * (49839491094477870142991608420262885523673877803279296564670955176119977993355144694175392443533828561833647417548703746628668 : Int) * (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) = (-14462407152376455526939971945359711071235744967042228710411872457610287889648265576343615014682194645008927188348932297843905926550102636 : Int) * 1908843584075 * 49453171732758238020961196064201474798335432739821824257445522323530026890777683938718841209557308702844942891407012939453125 := rfl
  have hBridge22 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0) = N3.frac (-14462407152376455526939971945359711071235744967042228710411872457610287889648265576343615014682194645008927188348932297843905926550102636) (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14462407152376455526939971945359711071235744967042228710411872457610287889648265576343615014682194645008927188348932297843905926550102636 : Int) * (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) = (-28924814304752911053879943890719422142471489934084457420823744915220575779296531152687230029364389290017854376697864595687811853100205272 : Int) * 1 * 94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) = N3.frac (-28924814304752911053879943890719422142471489934084457420823744915220575779296531152687230029364389290017854376697864595687811853100205272) (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4466984579883566743144559912022525933694596723151865806454301820576173379785867030157374160744478077484795017412180162408688178264131552718286216259002685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290179671477 : Int) * (356454265668801257564411446938497807925420796714387566325259118818474584366692752002197297073523779611840836213931383673898182472628754321 : Int) * (4466984579883566743144559912022525933694596723151865806454301820576173379785867030157374160744478077484795017412180162408688178264131552718286216259002685546875 : Int) = (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 1908843584075 * 2340152235180761319784493569609676785321070583985987566729486805908692971955273134239546300969473308564230959675040006019194172911703586578369140625 := rfl
  have hBridge32 : ((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) = N3.frac (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117) (4466984579883566743144559912022525933694596723151865806454301820576173379785867030157374160744478077484795017412180162408688178264131552718286216259002685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1908843584075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-290179671477 : Int) * (-290179671477 : Int) * (3643683828464291593605625 : Int) = (84204241738499647361529 : Int) * 1908843584075 * 1908843584075 := rfl
  have hBridge37 : (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) = N3.frac (84204241738499647361529) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082P03LogY ^ 2) = (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogY) := pow_two q11EdgeS004G000082P03LogY
  have hBridge39 : (q11EdgeS004G000082P03LogY ^ 2) = N3.frac (84204241738499647361529) (3643683828464291593605625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3643683828464291593605625 - (84204241738499647361529 : Int) * 1) * (3643683828464291593605625 : Int) = (3559479586725791946244096 : Int) * 1 * 3643683828464291593605625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2)) = N3.frac (3559479586725791946244096) (3643683828464291593605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4466984579883566743144559912022525933694596723151865806454301820576173379785867030157374160744478077484795017412180162408688178264131552718286216259002685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3643683828464291593605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4363754149606305836408524745152651624046119770689608263662728086666882660955966734996362394364502818446748841872799643158958876403045498880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3559479586725791946244096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 3643683828464291593605625 * (4363754149606305836408524745152651624046119770689608263662728086666882660955966734996362394364502818446748841872799643158958876403045498880000000000000000000000 : Int) = (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 4466984579883566743144559912022525933694596723151865806454301820576173379785867030157374160744478077484795017412180162408688178264131552718286216259002685546875 * (3559479586725791946244096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))) = N3.frac (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117) (4363754149606305836408524745152651624046119770689608263662728086666882660955966734996362394364502818446748841872799643158958876403045498880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4363754149606305836408524745152651624046119770689608263662728086666882660955966734996362394364502818446748841872799643158958876403045498880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * (2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 : Int) = (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 1 * 4363754149606305836408524745152651624046119770689608263662728086666882660955966734996362394364502818446748841872799643158958876403045498880000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2)))) = N3.frac (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117) (2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G000082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202332989075 : Int) * 1099511627776 - (809331956299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809331956299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (809331956299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (809331956299 : Int) = (1 : Int) * 1099511627776 * (809331956299 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) / q11EdgeS004G000082P03LogDown) = N3.frac (1) (809331956299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28924814304752911053879943890719422142471489934084457420823744915220575779296531152687230029364389290017854376697864595687811853100205272 : Int) * 2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 - (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375) * (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Int) = (-10295728608353127732244068661503518759854620427257025285634056830587268147794007697815437937724755354341155117443489395158009060538943325482369459837022174520013 : Int) * 94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 * 2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) = N3.frac (-10295728608353127732244068661503518759854620427257025285634056830587268147794007697815437937724755354341155117443489395158009060538943325482369459837022174520013) (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10295728608353127732244068661503518759854620427257025285634056830587268147794007697815437937724755354341155117443489395158009060538943325482369459837022174520013 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000) * (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Int) = (36285019227675011358730946973115687373778636252954989736755016727476344217799838437302859898491430867109625776658037948038154457896277847898716346343935020555571 : Int) * 33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogK : Rat) * L2.lo)) = N3.frac (36285019227675011358730946973115687373778636252954989736755016727476344217799838437302859898491430867109625776658037948038154457896277847898716346343935020555571) (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28924814304752911053879943890719422142471489934084457420823744915220575779296531152687230029364389290017854376697864595687811853100205272 : Int) * 2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 + (103435781708348028608445374839471511327683253707564584995517239225643463289801022876994645646932503882511324431771573405111815889854811473451524202117 : Int) * 94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375) * (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) = (-51478643025836528278134746901817006073994489391821905357205338063626685898220945142447832165566601342078169989310703013297222998307496980374206332273576145474047 : Int) * 94398369574234713149413504471689126956955395275147587992487086336107478236073202773611635518182181288449729937822056098935604095458984375 * 2181877074803152918204262372576325812023059885344804131831364043333441330477983367498181197182251409223374420936399821579479438201522749440000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) = N3.frac (-51478643025836528278134746901817006073994489391821905357205338063626685898220945142447832165566601342078169989310703013297222998307496980374206332273576145474047) (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809331956299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51478643025836528278134746901817006073994489391821905357205338063626685898220945142447832165566601342078169989310703013297222998307496980374206332273576145474047 : Int) * 809331956299 + (1 : Int) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000) * (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) = (-51478643025628944068154812418768213926391722258044540660917332015882166561508799179969769484798786447304069774524739630194258341968345231254206332273576145474047 : Int) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 * 809331956299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) / q11EdgeS004G000082P03LogDown)) = N3.frac (-51478643025628944068154812418768213926391722258044540660917332015882166561508799179969769484798786447304069774524739630194258341968345231254206332273576145474047) (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51478643025628944068154812418768213926391722258044540660917332015882166561508799179969769484798786447304069774524739630194258341968345231254206332273576145474047 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000) * (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Int) = (181425096154511751387056274823847502291178017548392288626079586996778995102762461558295069661175754098544554600348963802806958911031966208174462532114244333317633 : Int) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) / q11EdgeS004G000082P03LogDown)) + ((q11EdgeS004G000082P03LogK : Rat) * L2.hi)) = N3.frac (181425096154511751387056274823847502291178017548392288626079586996778995102762461558295069661175754098544554600348963802806958911031966208174462532114244333317633) (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1187342967019 : Int) * 33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 ≤ (36285019227675011358730946973115687373778636252954989736755016727476344217799838437302859898491430867109625776658037948038154457896277847898716346343935020555571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24722341297649590650796860954025324848713571862324215410636781755013884224917494364228470492475734712137184228093491929078484830379492071375380796227890075140096 rfl
  have hInt115 : (36285019227675011358730946973115687373778636252954989736755016727476344217799838437302859898491430867109625776658037948038154457896277847898716346343935020555571 : Int) * 1099511627776 < ((1187342967019 : Int)+1) * 33600906951968554940345640537675417505155122234309983630203006267334996489360943859471990436606671702039966082420557252323983348303450341376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8878565654318964289548779583650092656441550371985768219566224512321112264443449495243519944130936989902781854327065323245498517923958270000619203772109924859903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogK : Rat) * L2.lo))) = N3.frac (1187342967019) 1099511627776 := root129_rdn_cert (1187342967019 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1187342967126 : Int)-1) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 < (181425096154511751387056274823847502291178017548392288626079586996778995102762461558295069661175754098544554600348963802806958911031966208174462532114244333317633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57614361260019503172322053644792513833120916589696166391747684217478616249526754323717202560490522912664578107704017300550213497359799758855461722254570273374207 rfl
  have hInt119 : (181425096154511751387056274823847502291178017548392288626079586996778995102762461558295069661175754098544554600348963802806958911031966208174462532114244333317633 : Int) * 1099511627776 ≤ (1187342967126 : Int) * 168004534759842774701728202688377087525775611171549918151015031336674982446804719297359952183033358510199830412102786261619916741517251706880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110390173499823271529406149043584573692654694581853751759267347119196366197277964973642749622542835597535252304398768961069703244157451948024538277745429726625792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) / q11EdgeS004G000082P03LogDown)) + ((q11EdgeS004G000082P03LogK : Rat) * L2.hi))) = N3.frac (1187342967126) 1099511627776 := root129_rup_cert (1187342967126 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082P03LogPositive.lo = N3.frac (1187342967019) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082P03LogPositive.hi = N3.frac (593671483563) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1187342967019 : Int) * 1099511627776 = (1187342967019 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogK : Rat) * L2.lo))) = q11EdgeS004G000082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1187342967126 : Int) * 549755813888 = (593671483563 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082P03LogY * q11EdgeS004G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P03LogY) * q11EdgeS004G000082P03LogP6) / ((1 : Rat) - (q11EdgeS004G000082P03LogY ^ 2))))) + ((q11EdgeS004G000082P03LogUp - q11EdgeS004G000082P03LogDown) / q11EdgeS004G000082P03LogDown)) + ((q11EdgeS004G000082P03LogK : Rat) * L2.hi))) = q11EdgeS004G000082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082P03LogValue : QI := ⟨((1187342967019 : Rat) / 1099511627776), ((593671483563 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082P03LogValue_exact : logI q11EdgeS004G000082P03LogArgument = q11EdgeS004G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P03LogArgument q11EdgeS004G000082P03LogK q11EdgeS004G000082P03LogPositive q11EdgeS004G000082P03LogValue q11EdgeS004G000082P03LogK_exact q11EdgeS004G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03LogArgument = N3.frac (8339262442249866287192782662246466665121) (2832310015366426475187389076607126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2832310015366426475187389076607126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2832310015366426475187389076607126562499 rfl
  have hInt7 : (0 : Int) * 2832310015366426475187389076607126562500 < (8339262442249866287192782662246466665121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8339262442249866287192782662246466665120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P03LogPositive.lo = N3.frac (1187342967019) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P03LogPositive.hi = N3.frac (593671483563) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G000082P03LogValue.lo = N3.frac (1187342967019) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P03LogValue.hi = N3.frac (593671483563) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1187342967019 : Int) * 1099511627776 = (1187342967019 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P03LogPositive.lo = q11EdgeS004G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (593671483563 : Int) * 549755813888 = (593671483563 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G000082P03LogPositive.hi = q11EdgeS004G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P03AtanMagnitude : Rat := ((86574281216095336239 : Rat) / 29054367557500000000)
def q11EdgeS004G000082P03AtanReduced : Rat := ((29054367557500000000 : Rat) / 86574281216095336239)
def q11EdgeS004G000082P03AtanRatio : Rat := ((29643189013904663761 : Rat) / 375351492421881344956)
def q11EdgeS004G000082P03AtanDown : Rat := ((86833359299 : Rat) / 1099511627776)
def q11EdgeS004G000082P03AtanUp : Rat := ((21708339825 : Rat) / 274877906944)
def q11EdgeS004G000082P03AtanIndex : Nat := 1
theorem q11EdgeS004G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P03AtanArgument = q11EdgeS004G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P03AtanArgument = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29054367557500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29054367557499999999 rfl
  have hInt5 : (0 : Int) * 29054367557500000000 ≤ (86574281216095336239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86574281216095336239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P03AtanMagnitude = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hInt8 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86574281216095336239 : Int) * 29054367557500000000 = (86574281216095336239 : Int) * 29054367557500000000 := rfl
  have hBridge11 : q11EdgeS004G000082P03AtanArgument = q11EdgeS004G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P03AtanMagnitude = q11EdgeS004G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P03AtanMagnitude = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29054367557500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29054367557499999999 rfl
  have hInt5 : (1 : Int) * 29054367557500000000 < (86574281216095336239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57519913658595336238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29054367557500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29054367557500000000 * (86574281216095336239 : Int) = (29054367557500000000 : Int) * 1 * (86574281216095336239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P03AtanMagnitude) = N3.frac (29054367557500000000) (86574281216095336239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P03AtanReduced = N3.frac (29054367557500000000) (86574281216095336239) := rfl
  have hInt14 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29054367557500000000 : Int) * 86574281216095336239 = (29054367557500000000 : Int) * 86574281216095336239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P03AtanMagnitude) = q11EdgeS004G000082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P03AtanIndex_exact : atIdx q11EdgeS004G000082P03AtanReduced = q11EdgeS004G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P03AtanReduced = N3.frac (29054367557500000000) (86574281216095336239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (86574281216095336239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86574281216095336238 rfl
  have hInt12 : (1 : Int) * 86574281216095336239 ≤ (29054367557500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145860659243904663761 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (86574281216095336239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86574281216095336238 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (29054367557500000000 : Int) * 8 < (3 : Int) * 86574281216095336239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27287903188286008716 rfl
  have hBridge25 : q11EdgeS004G000082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082P03AtanIndex]
theorem q11EdgeS004G000082P03AtanRatio_exact : (q11EdgeS004G000082P03AtanReduced - (q11EdgeS004G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P03AtanReduced * ((q11EdgeS004G000082P03AtanIndex : Rat) / 4)) = q11EdgeS004G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P03AtanReduced = N3.frac (29054367557500000000) (86574281216095336239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346297124864381344956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29054367557500000000 : Int) * 4 - (1 : Int) * 86574281216095336239) * (346297124864381344956 : Int) = (29643189013904663761 : Int) * 86574281216095336239 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082P03AtanReduced - ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (29643189013904663761) (346297124864381344956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29054367557500000000 : Int) * (1 : Int) * (86574281216095336239 : Int) = (7263591889375000000 : Int) * 86574281216095336239 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082P03AtanReduced * ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7263591889375000000) (86574281216095336239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 86574281216095336239 + (7263591889375000000 : Int) * 1) * (86574281216095336239 : Int) = (93837873105470336239 : Int) * 1 * 86574281216095336239 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P03AtanReduced * ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93837873105470336239) (86574281216095336239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (346297124864381344956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86574281216095336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375351492421881344956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93837873105470336239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29643189013904663761 : Int) * 86574281216095336239 * (375351492421881344956 : Int) = (29643189013904663761 : Int) * 346297124864381344956 * (93837873105470336239 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P03AtanReduced - ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P03AtanReduced * ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29643189013904663761) (375351492421881344956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P03AtanRatio = N3.frac (29643189013904663761) (375351492421881344956) := rfl
  have hInt35 : (375351492421881344956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (375351492421881344956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29643189013904663761 : Int) * 375351492421881344956 = (29643189013904663761 : Int) * 375351492421881344956 := rfl
  have hBridge38 : ((q11EdgeS004G000082P03AtanReduced - ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P03AtanReduced * ((q11EdgeS004G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P03AtanDown_exact : rdn q11EdgeS004G000082P03AtanRatio = q11EdgeS004G000082P03AtanDown := by
  have hBridge1 : q11EdgeS004G000082P03AtanRatio = N3.frac (29643189013904663761) (375351492421881344956) := rfl
  have hInt2 : 0 < (375351492421881344956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86833359299 : Int) * 375351492421881344956 ≤ (29643189013904663761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264858633425358879692 rfl
  have hInt4 : (29643189013904663761 : Int) * 1099511627776 < ((86833359299 : Int)+1) * 375351492421881344956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110492858996522465263 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P03AtanRatio) = N3.frac (86833359299) 1099511627776 := root129_rdn_cert (86833359299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86833359299 : Int) * 1099511627776 = (86833359299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P03AtanRatio) = q11EdgeS004G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P03AtanUp_exact : rup q11EdgeS004G000082P03AtanRatio = q11EdgeS004G000082P03AtanUp := by
  have hBridge1 : q11EdgeS004G000082P03AtanRatio = N3.frac (29643189013904663761) (375351492421881344956) := rfl
  have hInt2 : 0 < (375351492421881344956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86833359300 : Int)-1) * 375351492421881344956 < (29643189013904663761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264858633425358879691 rfl
  have hInt4 : (29643189013904663761 : Int) * 1099511627776 ≤ (86833359300 : Int) * 375351492421881344956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110492858996522465264 rfl
  have hBridge5 : (rup q11EdgeS004G000082P03AtanRatio) = N3.frac (86833359300) 1099511627776 := root129_rup_cert (86833359300 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P03AtanUp = N3.frac (21708339825) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86833359300 : Int) * 274877906944 = (21708339825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P03AtanRatio) = q11EdgeS004G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P03AtanH0 : Rat := ((8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082P03AtanH1 : Rat := ((2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082P03AtanH2 : Rat := ((1218996555975478896729871187587427050890971452478947401003795801631165396093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082P03AtanH3 : Rat := ((143990362619358513812311228222413288173746163242735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P03AtanH4 : Rat := ((13230323725176577853825327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P03AtanP1 : Rat := ((7540032287149229771401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P03AtanP2 : Rat := ((56852086891252844958112607972846394717502801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P03AtanP3 : Rat := ((428666570751859932795225677496625475369721161051915843966807194201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P03AtanP4 : Rat := ((3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P03AtanP5 : Rat := ((24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P03AtanP6 : Rat := ((183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P03AtanH6_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 6 0 = q11EdgeS004G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P03AtanH5_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 5 1 = q11EdgeS004G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7540032287149229771401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH6)) = q11EdgeS004G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 5 0 q11EdgeS004G000082P03AtanH6 q11EdgeS004G000082P03AtanH5 q11EdgeS004G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ded4b758c11c45c1 : q11EdgeS004G000082P03AtanH4 = N3.frac (13230323725176577853825327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanH4_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 4 2 = q11EdgeS004G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH4 = N3.frac (13230323725176577853825327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded4b758c11c45c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7540032287149229771401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7540032287149229771401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH5) = N3.frac (-7540032287149229771401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7540032287149229771401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230323725176577853825327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH5)) = N3.frac (13230323725176577853825327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230323725176577853825327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230323725176577853825327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH5)) = q11EdgeS004G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 4 1 q11EdgeS004G000082P03AtanH5 q11EdgeS004G000082P03AtanH4 q11EdgeS004G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_919ae90ea0e93c6d : q11EdgeS004G000082P03AtanH3 = N3.frac (143990362619358513812311228222413288173746163242735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanH3_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 3 3 = q11EdgeS004G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH3 = N3.frac (143990362619358513812311228222413288173746163242735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_919ae90ea0e93c6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH4 = N3.frac (13230323725176577853825327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded4b758c11c45c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7540032287149229771401 : Int) * (13230323725176577853825327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99757068057267869979081459499818681741594073127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH4) = N3.frac (-99757068057267869979081459499818681741594073127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99757068057267869979081459499818681741594073127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143990362619358513812311228222413288173746163242735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH4)) = N3.frac (143990362619358513812311228222413288173746163242735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143990362619358513812311228222413288173746163242735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143990362619358513812311228222413288173746163242735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH4)) = q11EdgeS004G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 3 2 q11EdgeS004G000082P03AtanH4 q11EdgeS004G000082P03AtanH3 q11EdgeS004G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26ef660a82e0fd80 : q11EdgeS004G000082P03AtanH2 = N3.frac (1218996555975478896729871187587427050890971452478947401003795801631165396093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanH2_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 2 4 = q11EdgeS004G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH2 = N3.frac (1218996555975478896729871187587427050890971452478947401003795801631165396093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ef660a82e0fd80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH3 = N3.frac (143990362619358513812311228222413288173746163242735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_919ae90ea0e93c6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7540032287149229771401 : Int) * (143990362619358513812311228222413288173746163242735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1085691983188288734270796085483096115494977611171307394895459172924021735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH3) = N3.frac (-1085691983188288734270796085483096115494977611171307394895459172924021735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1085691983188288734270796085483096115494977611171307394895459172924021735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218996555975478896729871187587427050890971452478947401003795801631165396093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH3)) = N3.frac (1218996555975478896729871187587427050890971452478947401003795801631165396093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218996555975478896729871187587427050890971452478947401003795801631165396093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218996555975478896729871187587427050890971452478947401003795801631165396093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH3)) = q11EdgeS004G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 2 3 q11EdgeS004G000082P03AtanH3 q11EdgeS004G000082P03AtanH2 q11EdgeS004G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8910824a41a53b8a : q11EdgeS004G000082P03AtanH1 = N3.frac (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanH1_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 1 5 = q11EdgeS004G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH1 = N3.frac (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8910824a41a53b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH2 = N3.frac (1218996555975478896729871187587427050890971452478947401003795801631165396093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ef660a82e0fd80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7540032287149229771401 : Int) * (1218996555975478896729871187587427050890971452478947401003795801631165396093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9191273389978824239017194488080731962746964995992772854571606809270933877389066009667180008536293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH2) = N3.frac (-9191273389978824239017194488080731962746964995992772854571606809270933877389066009667180008536293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9191273389978824239017194488080731962746964995992772854571606809270933877389066009667180008536293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH2)) = N3.frac (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH2)) = q11EdgeS004G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 1 4 q11EdgeS004G000082P03AtanH2 q11EdgeS004G000082P03AtanH1 q11EdgeS004G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34c11181d91c5558 : q11EdgeS004G000082P03AtanH0 = N3.frac (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanH0_exact : hsum (-q11EdgeS004G000082P03AtanDown ^ 2) 0 6 = q11EdgeS004G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge8 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (-7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P03AtanH0 = N3.frac (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34c11181d91c5558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P03AtanH1 = N3.frac (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8910824a41a53b8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7540032287149229771401 : Int) * (2457873753098672320927232876137751960403376758325941176434261450225392849399250769266854030403208987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18532447456100643534931994449495098711500534774440028057370551492906363356250681468722936920634641413712069649986838780787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH1) = N3.frac (-18532447456100643534931994449495098711500534774440028057370551492906363356250681468722936920634641413712069649986838780787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18532447456100643534931994449495098711500534774440028057370551492906363356250681468722936920634641413712069649986838780787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH1)) = N3.frac (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P03AtanDown ^ 2)) * q11EdgeS004G000082P03AtanH1)) = q11EdgeS004G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P03AtanDown ^ 2) 0 5 q11EdgeS004G000082P03AtanH1 q11EdgeS004G000082P03AtanH0 q11EdgeS004G000082P03AtanH1_exact hBridge33
theorem q11EdgeS004G000082P03AtanP0_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f8ec7d08e40a66f : q11EdgeS004G000082P03AtanP1 = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP1_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP1 = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8ec7d08e40a66f
  have hBridge2 : q11EdgeS004G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP0 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7540032287149229771401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7540032287149229771401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP0 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 0 q11EdgeS004G000082P03AtanP0 q11EdgeS004G000082P03AtanP1 q11EdgeS004G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a9c7c595894f918 : q11EdgeS004G000082P03AtanP2 = N3.frac (56852086891252844958112607972846394717502801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP2_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP2 = N3.frac (56852086891252844958112607972846394717502801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9c7c595894f918
  have hBridge2 : q11EdgeS004G000082P03AtanP1 = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8ec7d08e40a66f
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7540032287149229771401 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56852086891252844958112607972846394717502801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP1 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (56852086891252844958112607972846394717502801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56852086891252844958112607972846394717502801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56852086891252844958112607972846394717502801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP1 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 1 q11EdgeS004G000082P03AtanP1 q11EdgeS004G000082P03AtanP2 q11EdgeS004G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63aad516555789d0 : q11EdgeS004G000082P03AtanP3 = N3.frac (428666570751859932795225677496625475369721161051915843966807194201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP3_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP3 = N3.frac (428666570751859932795225677496625475369721161051915843966807194201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63aad516555789d0
  have hBridge2 : q11EdgeS004G000082P03AtanP2 = N3.frac (56852086891252844958112607972846394717502801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9c7c595894f918
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56852086891252844958112607972846394717502801 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (428666570751859932795225677496625475369721161051915843966807194201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP2 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (428666570751859932795225677496625475369721161051915843966807194201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428666570751859932795225677496625475369721161051915843966807194201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (428666570751859932795225677496625475369721161051915843966807194201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP2 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 2 q11EdgeS004G000082P03AtanP2 q11EdgeS004G000082P03AtanP3 q11EdgeS004G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e372a00dea9923a3 : q11EdgeS004G000082P03AtanP4 = N3.frac (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP4_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP4 = N3.frac (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e372a00dea9923a3
  have hBridge2 : q11EdgeS004G000082P03AtanP3 = N3.frac (428666570751859932795225677496625475369721161051915843966807194201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63aad516555789d0
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (428666570751859932795225677496625475369721161051915843966807194201 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP3 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP3 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 3 q11EdgeS004G000082P03AtanP3 q11EdgeS004G000082P03AtanP4 q11EdgeS004G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5740c9e078af30e : q11EdgeS004G000082P03AtanP5 = N3.frac (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP5_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP5 = N3.frac (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5740c9e078af30e
  have hBridge2 : q11EdgeS004G000082P03AtanP4 = N3.frac (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e372a00dea9923a3
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3232159783890563572938202418242608168631447586156908791537470106667675790309457442845601 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP4 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP4 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 4 q11EdgeS004G000082P03AtanP4 q11EdgeS004G000082P03AtanP5 q11EdgeS004G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_072cc50ec12e7815 : q11EdgeS004G000082P03AtanP6 = N3.frac (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanP6_exact : (q11EdgeS004G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P03AtanP6 = N3.frac (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_072cc50ec12e7815
  have hBridge2 : q11EdgeS004G000082P03AtanP5 = N3.frac (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5740c9e078af30e
  have hBridge3 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86833359299 : Int) * (86833359299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7540032287149229771401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P03AtanDown ^ 2) = (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanDown) := pow_two q11EdgeS004G000082P03AtanDown
  have hBridge10 : (q11EdgeS004G000082P03AtanDown ^ 2) = N3.frac (7540032287149229771401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24370589127760126280261620053681369127345265212334192718608585725649553265525439184572151041163674060168457001 : Int) * (7540032287149229771401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P03AtanP5 * (q11EdgeS004G000082P03AtanDown ^ 2)) = N3.frac (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P03AtanP5 * (q11EdgeS004G000082P03AtanDown ^ 2)) = q11EdgeS004G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P03AtanDown ^ 2) 5 q11EdgeS004G000082P03AtanP5 q11EdgeS004G000082P03AtanP6 q11EdgeS004G000082P03AtanP5_exact hBridge19
def q11EdgeS004G000082P03AtanSeries : QI := ⟨((12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901 : Rat) / (45045 * 2 ^ 520)), ((12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082P03AtanShifted : QI := ⟨((4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P03AtanPositive : QI := ⟨((18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P03AtanValue : QI := ⟨((342774607823 : Rat) / 274877906944), ((685549215647 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_67e19571e1caf7c6 : q11EdgeS004G000082P03AtanSeries.lo = N3.frac (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b4dc1ca82a67b8f : q11EdgeS004G000082P03AtanSeries.hi = N3.frac (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanSeries_exact : atser q11EdgeS004G000082P03AtanRatio = q11EdgeS004G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P03AtanRatio q11EdgeS004G000082P03AtanDown q11EdgeS004G000082P03AtanUp q11EdgeS004G000082P03AtanH0 q11EdgeS004G000082P03AtanP6 q11EdgeS004G000082P03AtanSeries
    q11EdgeS004G000082P03AtanDown_exact q11EdgeS004G000082P03AtanUp_exact q11EdgeS004G000082P03AtanH0_exact q11EdgeS004G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03AtanDown = N3.frac (86833359299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P03AtanUp = N3.frac (21708339825) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G000082P03AtanH0 = N3.frac (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34c11181d91c5558
  have hBridge7 : q11EdgeS004G000082P03AtanP6 = N3.frac (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_072cc50ec12e7815
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86833359299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86833359299 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (86833359299 : Int) * (8928963380115037619622827936540941045840930037378819443900864118920437646932104057922998212195042944511692421235583225767053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (775331885353142573577610711076114305057082307536036528944691108174795426190381496719683611434866807467518708119724655766847948025375847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) = N3.frac (775331885353142573577610711076114305057082307536036528944691108174795426190381496719683611434866807467518708119724655766847948025375847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86833359299 : Int) * (183755028880159337588813165639650530449633102360944156518025391391818793635822690007581105475078598411078245667535403644810128028401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) = N3.frac (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat)) = N3.frac (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((775331885353142573577610711076114305057082307536036528944691108174795426190381496719683611434866807467518708119724655766847948025375847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) - ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat))) = N3.frac (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((775331885353142573577610711076114305057082307536036528944691108174795426190381496719683611434866807467518708119724655766847948025375847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15956066445748997373219249934969375671328931200031909127804191580730902996880126198884987165601116026094487808051691804492792023724334509450899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12185143554660801916223096117691093134877861487308228001980938272177865218231069773077259645977924690383028269927296705664468714693080641609317171356141745068971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) + ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat))) = N3.frac (12185143554660801916223096117691093134877861487308228001980938272177865218231069773077259645977924690383028269927296705664468714693080641609317171356141745068971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21708339825 : Int) * 1099511627776 - (86833359299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082P03AtanUp - q11EdgeS004G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12185143554660801916223096117691093134877861487308228001980938272177865218231069773077259645977924690383028269927296705664468714693080641609317171356141745068971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) + ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P03AtanUp - q11EdgeS004G000082P03AtanDown)) = N3.frac (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P03AtanSeries.lo = N3.frac (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e19571e1caf7c6
  have hBridge52 : q11EdgeS004G000082P03AtanSeries.hi = N3.frac (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b4dc1ca82a67b8f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) - ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat))) = q11EdgeS004G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanH0) + ((q11EdgeS004G000082P03AtanDown * q11EdgeS004G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P03AtanUp - q11EdgeS004G000082P03AtanDown)) = q11EdgeS004G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2005340e4ed016af : q11EdgeS004G000082P03AtanShifted.lo = N3.frac (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_261a4e4094298128 : q11EdgeS004G000082P03AtanShifted.hi = N3.frac (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanShifted_exact : atanS q11EdgeS004G000082P03AtanReduced = q11EdgeS004G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P03AtanReduced q11EdgeS004G000082P03AtanRatio q11EdgeS004G000082P03AtanIndex q11EdgeS004G000082P03AtanSeries q11EdgeS004G000082P03AtanShifted
    q11EdgeS004G000082P03AtanIndex_exact q11EdgeS004G000082P03AtanRatio_exact q11EdgeS004G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P03AtanSeries.lo = N3.frac (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e19571e1caf7c6
  have hBridge9 : q11EdgeS004G000082P03AtanSeries.hi = N3.frac (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b4dc1ca82a67b8f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12185143554660691340682627077139296725475812149534825692487722051047609535183415307919491266703366417421970654193235870863958916468875506560592761717991250338901 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082P03AtanSeries.lo) = N3.frac (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12185143554801421079672079987753677182093894663550673605317281897668315943477394643052395988336243878795523265768191109776832476021406095673790712167763586046891 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082P03AtanSeries.hi) = N3.frac (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P03AtanShifted.lo = N3.frac (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2005340e4ed016af
  have hBridge21 : q11EdgeS004G000082P03AtanShifted.hi = N3.frac (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261a4e4094298128
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082P03AtanSeries.lo) = q11EdgeS004G000082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082P03AtanSeries.hi) = q11EdgeS004G000082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c482c0d3182d6f9a : q11EdgeS004G000082P03AtanPositive.lo = N3.frac (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b5bb5779c73c3fb : q11EdgeS004G000082P03AtanPositive.hi = N3.frac (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P03AtanPositive_exact : atanP q11EdgeS004G000082P03AtanMagnitude = q11EdgeS004G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P03AtanMagnitude q11EdgeS004G000082P03AtanReduced q11EdgeS004G000082P03AtanShifted q11EdgeS004G000082P03AtanPositive
    q11EdgeS004G000082P03AtanReduced_exact q11EdgeS004G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03AtanMagnitude = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29054367557500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29054367557499999999 rfl
  have hInt7 : (1 : Int) * 29054367557500000000 < (86574281216095336239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57519913658595336238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P03AtanShifted.lo = N3.frac (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2005340e4ed016af
  have hBridge24 : q11EdgeS004G000082P03AtanShifted.hi = N3.frac (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261a4e4094298128
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4774273291406226808519448295521714344423612436036184694073913476316629188853778796967473064452390269598113263487822069849495717835480623556538025399466401074133695488788004283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P03AtanShifted.hi) = N3.frac (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4774273291392805774727078670314293635650052652528792834036924115534419639859699880260251316641165820608110315624381512432405695567265458955833821755742000369890283747114222149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P03AtanShifted.lo) = N3.frac (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P03AtanPositive.lo = N3.frac (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c482c0d3182d6f9a
  have hBridge46 : q11EdgeS004G000082P03AtanPositive.hi = N3.frac (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5bb5779c73c3fb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P03AtanShifted.hi) = q11EdgeS004G000082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P03AtanShifted.lo) = q11EdgeS004G000082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P03AtanValue_exact : atanI q11EdgeS004G000082P03AtanArgument = q11EdgeS004G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P03AtanArgument q11EdgeS004G000082P03AtanMagnitude q11EdgeS004G000082P03AtanPositive q11EdgeS004G000082P03AtanValue
    q11EdgeS004G000082P03AtanMagnitude_exact q11EdgeS004G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03AtanArgument = N3.frac (86574281216095336239) (29054367557500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29054367557500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29054367557499999999 rfl
  have hInt7 : (0 : Int) * 29054367557500000000 ≤ (86574281216095336239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86574281216095336239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P03AtanPositive.lo = N3.frac (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c482c0d3182d6f9a
  have hBridge10 : q11EdgeS004G000082P03AtanPositive.hi = N3.frac (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5bb5779c73c3fb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1371098431292 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3256347998270663768781497827716107927114517827706413388825871644944508278011282707898946513371645664780988633551486007660393667372424699427151455425951760072957197164899991552 rfl
  have hInt13 : (18387099687054270121453520332343684112505820377895741863813868850355987965330922855641132883247497081888563562510031024560733497624251471850565746579148543069351224243358007877 : Int) * 1099511627776 < ((1371098431292 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11488639994997507284692915161643812454045346268694571955401614322644526407893573824572743617510389611105180435101108332200625464738516053581566897100392431927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P03AtanPositive.lo) = N3.frac (1371098431292) 1099511627776 := root129_rdn_cert (1371098431292 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1371098431294 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3267942797548950485456582401904832531703257421982166366203277408975420593986621654473283902584905827484713674507607180847497319919502508403535580148917389213317128443444330495 rfl
  have hInt17 : (18387099687067691155319614897517445676546752226349933325756657531620202441046139202186299804488245813540924961027881758357254365235729608150575045883427647538638227747663510971 : Int) * 1099511627776 ≤ (1371098431294 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11477045195719220568017830587455087849456606674418818978024208558613614091918234877998406228297129448401455394144987159013521812191438244605182772377426802786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G000082P03AtanPositive.hi) = N3.frac (1371098431294) 1099511627776 := root129_rup_cert (1371098431294 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P03AtanValue.lo = N3.frac (342774607823) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G000082P03AtanValue.hi = N3.frac (685549215647) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1371098431292 : Int) * 274877906944 = (342774607823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P03AtanPositive.lo) = q11EdgeS004G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1371098431294 : Int) * 549755813888 = (685549215647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P03AtanPositive.hi) = q11EdgeS004G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P03 : EV := ⟨⟨((-37170141839 : Rat) / 549755813888), ((-74340283589 : Rat) / 1099511627776)⟩, ⟨((1187342967019 : Rat) / 2199023255552), ((593671483563 : Rat) / 1099511627776)⟩, ⟨((342774607823 : Rat) / 274877906944), ((685549215647 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G000082P03AtU_exact : edge q11EdgeS004G000082P03U q11EdgeS004G000082Y = q11EdgeS004G000082P03 := by
  refine q11Edge082_exact q11EdgeS004G000082P03U q11EdgeS004G000082Y q11EdgeS004G000082P03LogArgument q11EdgeS004G000082P03AtanArgument q11EdgeS004G000082P03LogValue q11EdgeS004G000082P03AtanValue q11EdgeS004G000082P03
    q11EdgeS004G000082P03LogArgument_exact q11EdgeS004G000082P03AtanArgument_exact q11EdgeS004G000082P03LogValue_exact q11EdgeS004G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P03U = N3.frac (86574281216095336239) (53219451475625211250) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (53219451475625211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53219451475625211249 rfl
  have hInt18 : (0 : Int) * 53219451475625211250 ≤ (86574281216095336239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86574281216095336239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P03LogValue.lo = N3.frac (1187342967019) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P03LogValue.hi = N3.frac (593671483563) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1187342967019 : Int) * (2199023255552 : Int) = (1187342967019 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) = N3.frac (1187342967019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (593671483563 : Int) * (1099511627776 : Int) = (593671483563 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) = N3.frac (593671483563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P03AtanValue.lo = N3.frac (342774607823) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G000082P03AtanValue.hi = N3.frac (685549215647) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1187342967019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1011680288533 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1011680288533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86574281216095336239 : Int) * (-1011680288533 : Int) * (117030811442621042417582735360000 : Int) = (-87585493800236411889907171047387 : Int) * 53219451475625211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-87585493800236411889907171047387) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (342774607823 : Int) * (91430321439547689388736512 : Int) = (62244371531670980639515625 : Int) * 42575561180500169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.lo) = N3.frac (62244371531670980639515625) (91430321439547689388736512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-87585493800236411889907171047387 : Int) * 91430321439547689388736512 + (62244371531670980639515625 : Int) * 117030811442621042417582735360000) * (117030811442621042417582735360000 : Int) = (-7912698239697556671327171047387 : Int) * 117030811442621042417582735360000 * 91430321439547689388736512 := rfl
  have hBridge57 : ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.lo)) = N3.frac (-7912698239697556671327171047387) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((593671483563 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-505840144213 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-505840144213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (53219451475625211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86574281216095336239 : Int) * (-505840144213 : Int) * (58515405721310521208791367680000 : Int) = (-43792746895486481899892485034907 : Int) * 53219451475625211250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-43792746895486481899892485034907) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (685549215647 : Int) * (182860642879095378777473024 : Int) = (124488743063523551076265625 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.hi) = N3.frac (124488743063523551076265625) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-43792746895486481899892485034907 : Int) * 182860642879095378777473024 + (124488743063523551076265625 : Int) * 58515405721310521208791367680000) * (58515405721310521208791367680000 : Int) = (-3956349115158945555487485034907 : Int) * 58515405721310521208791367680000 * 182860642879095378777473024 := rfl
  have hBridge77 : ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.hi)) = N3.frac (-3956349115158945555487485034907) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117030811442621042417582735360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-74340283678 : Int) * 117030811442621042417582735360000 ≤ (-7912698239697556671327171047387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80826355554225417127942252658688 rfl
  have hInt80 : (-7912698239697556671327171047387 : Int) * 1099511627776 < ((-74340283678 : Int)+1) * 117030811442621042417582735360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36204455888395625289640482701311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.lo))) = N3.frac (-74340283678) 1099511627776 := root129_rdn_cert (-74340283678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58515405721310521208791367680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-74340283589 : Int)-1) * 58515405721310521208791367680000 < (-3956349115158945555487485034907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47583148430454674548124620423167 rfl
  have hInt84 : (-3956349115158945555487485034907 : Int) * 1099511627776 ≤ (-74340283589 : Int) * 58515405721310521208791367680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10932257290855846660666747256832 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.hi))) = N3.frac (-74340283589) 1099511627776 := root129_rup_cert (-74340283589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P03.g.lo = N3.frac (-37170141839) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-74340283678 : Int) * 549755813888 = (-37170141839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.lo))) = q11EdgeS004G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P03.g.hi = N3.frac (-74340283589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-74340283589 : Int) * 1099511627776 = (-74340283589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P03AtanValue.hi))) = q11EdgeS004G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P03.l.lo = N3.frac (1187342967019) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1187342967019 : Int) * 2199023255552 = (1187342967019 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.lo) = q11EdgeS004G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P03.l.hi = N3.frac (593671483563) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (593671483563 : Int) * 1099511627776 = (593671483563 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P03LogValue.hi) = q11EdgeS004G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P03.a.lo = N3.frac (342774607823) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (342774607823 : Int) * 274877906944 = (342774607823 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G000082P03AtanValue.lo = q11EdgeS004G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P03.a.hi = N3.frac (685549215647) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (685549215647 : Int) * 549755813888 = (685549215647 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G000082P03AtanValue.hi = q11EdgeS004G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P03_exact : edge (q11EdgeS004G000082X - pinnedEdge 3) q11EdgeS004G000082Y = q11EdgeS004G000082P03 := by
  rw [q11EdgeS004G000082P03U_exact]
  exact q11EdgeS004G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
