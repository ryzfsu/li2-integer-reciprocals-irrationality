/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082P01U : Rat := ((5052578811050005815023 : Rat) / 2549354891374703322500)
def q11EdgeS003G021082P01LogArgument : Rat := ((26175607606516694597632116136842114492490529 : Rat) / 6499210362176125376919053274892539006250000)
def q11EdgeS003G021082P01AtanArgument : Rat := ((5052578811050005815023 : Rat) / 804397267925000000000)
theorem q11EdgeS003G021082P01U_exact : q11EdgeS003G021082X - pinnedEdge 1 = q11EdgeS003G021082P01U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (12 : Int) * 5098709782749406645000) * (2549354891374703322500 : Int) = (5052578811050005815023 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 1) = N3.frac (5052578811050005815023) (2549354891374703322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P01U = N3.frac (5052578811050005815023) (2549354891374703322500) := rfl
  have hInt9 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5052578811050005815023 : Int) * 2549354891374703322500 = (5052578811050005815023 : Int) * 2549354891374703322500 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 1) = q11EdgeS003G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P01LogArgument_exact : q11EdgeS003G021082P01U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P01LogArgument := by
  have hBridge1 : q11EdgeS003G021082P01U = N3.frac (5052578811050005815023) (2549354891374703322500) := rfl
  have hInt2 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5052578811050005815023 : Int) * (5052578811050005815023 : Int) * (6499210362176125376919053274892539006250000 : Int) = (25528552641871490363826491136842114492490529 : Int) * 2549354891374703322500 * 2549354891374703322500 := rfl
  have hBridge6 : (q11EdgeS003G021082P01U * q11EdgeS003G021082P01U) = N3.frac (25528552641871490363826491136842114492490529) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01U ^ 2) = (q11EdgeS003G021082P01U * q11EdgeS003G021082P01U) := pow_two q11EdgeS003G021082P01U
  have hBridge8 : (q11EdgeS003G021082P01U ^ 2) = N3.frac (25528552641871490363826491136842114492490529) (6499210362176125376919053274892539006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25528552641871490363826491136842114492490529 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 6499210362176125376919053274892539006250000) * (6499210362176125376919053274892539006250000 : Int) = (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P01U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P01LogArgument = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := rfl
  have hInt23 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 = (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P01U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P01AtanArgument_exact : q11EdgeS003G021082P01U / q11EdgeS003G021082Y = q11EdgeS003G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P01U = N3.frac (5052578811050005815023) (2549354891374703322500) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5052578811050005815023 : Int) * 1019741956549881329 * (804397267925000000000 : Int) = (5052578811050005815023 : Int) * 2549354891374703322500 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P01U / q11EdgeS003G021082Y) = N3.frac (5052578811050005815023) (804397267925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P01AtanArgument = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hInt10 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5052578811050005815023 : Int) * 804397267925000000000 = (5052578811050005815023 : Int) * 804397267925000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P01U / q11EdgeS003G021082Y) = q11EdgeS003G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P01LogK : Int := 2
def q11EdgeS003G021082P01LogDown : Rat := ((1107072372013 : Rat) / 1099511627776)
def q11EdgeS003G021082P01LogUp : Rat := ((553536186007 : Rat) / 549755813888)
def q11EdgeS003G021082P01LogY : Rat := ((7560744237 : Rat) / 2206583999789)
theorem q11EdgeS003G021082P01LogK_exact : logRed q11EdgeS003G021082P01LogArgument = q11EdgeS003G021082P01LogK := by
  have hBridge1 : q11EdgeS003G021082P01LogArgument = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := rfl
  have hInt2 : (6499210362176125376919053274892539006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8834806475923755317518923016649379091569 : Int) * 26175607606516694597632116136842114492490529 + (-35582234564855875620326458726047325605017 : Int) * 6499210362176125376919053274892539006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P01LogArgument.num = (26175607606516694597632116136842114492490529 : Int) ∧ q11EdgeS003G021082P01LogArgument.den = (6499210362176125376919053274892539006250000 : Nat) := N3.canonical hInt2 (8834806475923755317518923016649379091569) (-35582234564855875620326458726047325605017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26175607606516694597632116136842114492490529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26175607606516694597632116136842114492490529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26175607606516694597632116136842114492490529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6499210362176125376919053274892539006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6499210362176125376919053274892539006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6499210362176125376919053274892539006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26175607606516694597632116136842114492490529 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P01LogArgument / pow2z (2 : Int)) = N3.frac (26175607606516694597632116136842114492490529) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26175607606516694597632116136842114492490529 : Int) * 3 ≤ (4 : Int) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25460542975267922237808503987754280622528413 rfl
  have hBridge42 : (q11EdgeS003G021082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt45 : (2 : Int) * 25996841448704501507676213099570156025000000 ≤ (26175607606516694597632116136842114492490529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26533139922141080777543922211386031427471587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26175607606516694597632116136842114492490529 : Int) - (Nat.log2 6499210362176125376919053274892539006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G021082P01LogDown_exact : rdn (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK) = q11EdgeS003G021082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogArgument = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := rfl
  have hInt10 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26175607606516694597632116136842114492490529 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK) = N3.frac (26175607606516694597632116136842114492490529) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25996841448704501507676213099570156025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1107072372013 : Int) * 25996841448704501507676213099570156025000000 ≤ (26175607606516694597632116136842114492490529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3850432347713405116354488646768340728333504 rfl
  have hInt18 : (26175607606516694597632116136842114492490529 : Int) * 1099511627776 < ((1107072372013 : Int)+1) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22146409100991096391321724452801815296666495 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK)) = N3.frac (1107072372013) 1099511627776 := root129_rdn_cert (1107072372013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P01LogDown = N3.frac (1107072372013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1107072372013 : Int) * 1099511627776 = (1107072372013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK)) = q11EdgeS003G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P01LogUp_exact : rup (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK) = q11EdgeS003G021082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogArgument = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := rfl
  have hInt10 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26175607606516694597632116136842114492490529 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (26175607606516694597632116136842114492490529 : Int) * 6499210362176125376919053274892539006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK) = N3.frac (26175607606516694597632116136842114492490529) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25996841448704501507676213099570156025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1107072372014 : Int)-1) * 25996841448704501507676213099570156025000000 < (26175607606516694597632116136842114492490529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3850432347713405116354488646768340728333503 rfl
  have hInt18 : (26175607606516694597632116136842114492490529 : Int) * 1099511627776 ≤ (1107072372014 : Int) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22146409100991096391321724452801815296666496 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK)) = N3.frac (1107072372014) 1099511627776 := root129_rup_cert (1107072372014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P01LogUp = N3.frac (553536186007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1107072372014 : Int) * 549755813888 = (553536186007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P01LogArgument / pow2z q11EdgeS003G021082P01LogK)) = q11EdgeS003G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P01LogY_exact : logCoordinate q11EdgeS003G021082P01LogDown = q11EdgeS003G021082P01LogY := by
  have hBridge1 : q11EdgeS003G021082P01LogDown = N3.frac (1107072372013) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1107072372013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (7560744237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P01LogDown - (1 : Rat)) = N3.frac (7560744237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1107072372013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2206583999789 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P01LogDown + (1 : Rat)) = N3.frac (2206583999789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7560744237 : Int) * 1099511627776 * (2206583999789 : Int) = (7560744237 : Int) * 1099511627776 * (2206583999789 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P01LogDown - (1 : Rat)) / (q11EdgeS003G021082P01LogDown + (1 : Rat))) = N3.frac (7560744237) (2206583999789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P01LogDown = ((q11EdgeS003G021082P01LogDown - (1 : Rat)) / (q11EdgeS003G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P01LogDown = N3.frac (7560744237) (2206583999789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt23 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7560744237 : Int) * 2206583999789 = (7560744237 : Int) * 2206583999789 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P01LogDown = q11EdgeS003G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P01LogH0 : Rat := ((1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932 : Rat) / 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385)
def q11EdgeS003G021082P01LogH1 : Rat := ((216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489 : Rat) / 649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555)
def q11EdgeS003G021082P01LogH2 : Rat := ((8888268298677370628897349161878876746683608635789764041073527725474302341472 : Rat) / 44440968803495995927922286274513459677040965473886933040866660110945718612985)
def q11EdgeS003G021082P01LogH3 : Rat := ((260782539324585008307302646955314917561701051511975 : Rat) / 1825461105853551798185710900033337667976907791196957)
def q11EdgeS003G021082P01LogH4 : Rat := ((53559656913053793030899252 : Rat) / 482032281864357333652407579)
def q11EdgeS003G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P01LogP1 : Rat := ((57164853417328712169 : Rat) / 4869012948124821552044521)
def q11EdgeS003G021082P01LogP2 : Rat := ((3267820466224678141803646314636048684561 : Rat) / 23707287089007166210204037662770619064635166119441)
def q11EdgeS003G021082P01LogP3 : Rat := ((186804477945880497717564686765601150909198108003628643122809 : Rat) / 115431087801288301111486457855879116044262247984121904002251065223235632761)
def q11EdgeS003G021082P01LogP4 : Rat := ((10678650599476872816148091428190649867195332469945424720350550645439778479762721 : Rat) / 562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481)
def q11EdgeS003G021082P01LogP5 : Rat := ((610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849 : Rat) / 2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601)
def q11EdgeS003G021082P01LogP6 : Rat := ((34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481 : Rat) / 13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121)
theorem q11EdgeS003G021082P01LogH6_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 6 0 = q11EdgeS003G021082P01LogH6 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P01LogH5_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 5 1 = q11EdgeS003G021082P01LogH5 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4869012948124821552044521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH6)) = q11EdgeS003G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 5 0 q11EdgeS003G021082P01LogH6 q11EdgeS003G021082P01LogH5 q11EdgeS003G021082P01LogH6_exact hBridge32
theorem q11EdgeS003G021082P01LogH4_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 4 2 = q11EdgeS003G021082P01LogH4 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH4 = N3.frac (53559656913053793030899252) (482032281864357333652407579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53559142429373037072489731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (1 : Int) * (53559142429373037072489731 : Int) = (57164853417328712169 : Int) * 4869012948124821552044521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH5) = N3.frac (57164853417328712169) (53559142429373037072489731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53559142429373037072489731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482032281864357333652407579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53559142429373037072489731 + (57164853417328712169 : Int) * 9) * (482032281864357333652407579 : Int) = (53559656913053793030899252 : Int) * 9 * 53559142429373037072489731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH5)) = N3.frac (53559656913053793030899252) (482032281864357333652407579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482032281864357333652407579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482032281864357333652407579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53559656913053793030899252 : Int) * 482032281864357333652407579 = (53559656913053793030899252 : Int) * 482032281864357333652407579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH5)) = q11EdgeS003G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 4 1 q11EdgeS003G021082P01LogH5 q11EdgeS003G021082P01LogH4 q11EdgeS003G021082P01LogH5_exact hBridge32
theorem q11EdgeS003G021082P01LogH3_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 3 3 = q11EdgeS003G021082P01LogH3 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH3 = N3.frac (260782539324585008307302646955314917561701051511975) (1825461105853551798185710900033337667976907791196957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH4 = N3.frac (53559656913053793030899252) (482032281864357333652407579) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482032281864357333652407579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260780157979078828312244414290476809710986827313851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (53559656913053793030899252 : Int) * (260780157979078828312244414290476809710986827313851 : Int) = (340192215168570722604666405443978673460599732 : Int) * 4869012948124821552044521 * 482032281864357333652407579 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH4) = N3.frac (340192215168570722604666405443978673460599732) (260780157979078828312244414290476809710986827313851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260780157979078828312244414290476809710986827313851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1825461105853551798185710900033337667976907791196957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260780157979078828312244414290476809710986827313851 + (340192215168570722604666405443978673460599732 : Int) * 7) * (1825461105853551798185710900033337667976907791196957 : Int) = (260782539324585008307302646955314917561701051511975 : Int) * 7 * 260780157979078828312244414290476809710986827313851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH4)) = N3.frac (260782539324585008307302646955314917561701051511975) (1825461105853551798185710900033337667976907791196957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1825461105853551798185710900033337667976907791196957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1825461105853551798185710900033337667976907791196957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260782539324585008307302646955314917561701051511975 : Int) * 1825461105853551798185710900033337667976907791196957 = (260782539324585008307302646955314917561701051511975 : Int) * 1825461105853551798185710900033337667976907791196957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH4)) = q11EdgeS003G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 3 2 q11EdgeS003G021082P01LogH4 q11EdgeS003G021082P01LogH3 q11EdgeS003G021082P01LogH4_exact hBridge32
theorem q11EdgeS003G021082P01LogH2_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 2 4 = q11EdgeS003G021082P01LogH2 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH2 = N3.frac (8888268298677370628897349161878876746683608635789764041073527725474302341472) (44440968803495995927922286274513459677040965473886933040866660110945718612985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH3 = N3.frac (260782539324585008307302646955314917561701051511975) (1825461105853551798185710900033337667976907791196957) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1825461105853551798185710900033337667976907791196957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8888193760699199185584457254902691935408193094777386608173332022189143722597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (260782539324585008307302646955314917561701051511975 : Int) * (8888193760699199185584457254902691935408193094777386608173332022189143722597 : Int) = (14907595634288662578381395236962255083108202475486580039140657031723775 : Int) * 4869012948124821552044521 * 1825461105853551798185710900033337667976907791196957 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH3) = N3.frac (14907595634288662578381395236962255083108202475486580039140657031723775) (8888193760699199185584457254902691935408193094777386608173332022189143722597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8888193760699199185584457254902691935408193094777386608173332022189143722597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44440968803495995927922286274513459677040965473886933040866660110945718612985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8888193760699199185584457254902691935408193094777386608173332022189143722597 + (14907595634288662578381395236962255083108202475486580039140657031723775 : Int) * 5) * (44440968803495995927922286274513459677040965473886933040866660110945718612985 : Int) = (8888268298677370628897349161878876746683608635789764041073527725474302341472 : Int) * 5 * 8888193760699199185584457254902691935408193094777386608173332022189143722597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH3)) = N3.frac (8888268298677370628897349161878876746683608635789764041073527725474302341472) (44440968803495995927922286274513459677040965473886933040866660110945718612985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44440968803495995927922286274513459677040965473886933040866660110945718612985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44440968803495995927922286274513459677040965473886933040866660110945718612985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8888268298677370628897349161878876746683608635789764041073527725474302341472 : Int) * 44440968803495995927922286274513459677040965473886933040866660110945718612985 = (8888268298677370628897349161878876746683608635789764041073527725474302341472 : Int) * 44440968803495995927922286274513459677040965473886933040866660110945718612985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH3)) = q11EdgeS003G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 2 3 q11EdgeS003G021082P01LogH3 q11EdgeS003G021082P01LogH2 q11EdgeS003G021082P01LogH3_exact hBridge32
theorem q11EdgeS003G021082P01LogH1_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 1 5 = q11EdgeS003G021082P01LogH1 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH1 = N3.frac (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489) (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH2 = N3.frac (8888268298677370628897349161878876746683608635789764041073527725474302341472) (44440968803495995927922286274513459677040965473886933040866660110945718612985) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44440968803495995927922286274513459677040965473886933040866660110945718612985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (8888268298677370628897349161878876746683608635789764041073527725474302341472 : Int) * (216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185 : Int) = (508096554427781548927010247509315535254129866232203233988403364111763394537709054486251039772768 : Int) * 4869012948124821552044521 * 44440968803495995927922286274513459677040965473886933040866660110945718612985 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH2) = N3.frac (508096554427781548927010247509315535254129866232203233988403364111763394537709054486251039772768) (216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185 + (508096554427781548927010247509315535254129866232203233988403364111763394537709054486251039772768 : Int) * 3) * (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 : Int) = (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489 : Int) * 3 * 216383652531433262539623396217978102710668455407781718680299304500253796537805727289607489391088705185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH2)) = N3.frac (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489) (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489 : Int) * 649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 = (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489 : Int) * 649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH2)) = q11EdgeS003G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 1 4 q11EdgeS003G021082P01LogH2 q11EdgeS003G021082P01LogH1 q11EdgeS003G021082P01LogH2_exact hBridge32
theorem q11EdgeS003G021082P01LogH0_exact : hsum (q11EdgeS003G021082P01LogY ^ 2) 0 6 = q11EdgeS003G021082P01LogH0 := by
  have hBridge1 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt2 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge6 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge8 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P01LogH0 = N3.frac (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932) (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P01LogH1 = N3.frac (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489) (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555) := rfl
  have hInt19 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57164853417328712169 : Int) * (216385176821096545884270177248720630657274217797380415290001269710346131827989340416770948144208023489 : Int) * (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) = (4123208971553579506497210166334583225084106145379661516799821149187971918553070260499054416708345327548215685367090712547 : Int) * 4869012948124821552044521 * 649150957594299787618870188653934308132005366223345156040897913500761389613417181868822468173266115555 := rfl
  have hBridge23 : ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH1) = N3.frac (4123208971553579506497210166334583225084106145379661516799821149187971918553070260499054416708345327548215685367090712547) (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 + (4123208971553579506497210166334583225084106145379661516799821149187971918553070260499054416708345327548215685367090712547 : Int) * 1) * (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) = (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932 : Int) * 1 * 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH1)) = N3.frac (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932) (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932 : Int) * 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 = (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932 : Int) * 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P01LogY ^ 2) * q11EdgeS003G021082P01LogH1)) = q11EdgeS003G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 0 5 q11EdgeS003G021082P01LogH1 q11EdgeS003G021082P01LogH0 q11EdgeS003G021082P01LogH1_exact hBridge32
theorem q11EdgeS003G021082P01LogP0_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P01LogP0 := by
  have hBridge1 : q11EdgeS003G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P01LogP1_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P01LogP1 := by
  have hBridge1 : q11EdgeS003G021082P01LogP1 = N3.frac (57164853417328712169) (4869012948124821552044521) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57164853417328712169 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 1 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP0 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57164853417328712169 : Int) * 4869012948124821552044521 = (57164853417328712169 : Int) * 4869012948124821552044521 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP0 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 0 q11EdgeS003G021082P01LogP0 q11EdgeS003G021082P01LogP1 q11EdgeS003G021082P01LogP0_exact hBridge19
theorem q11EdgeS003G021082P01LogP2_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P01LogP2 := by
  have hBridge1 : q11EdgeS003G021082P01LogP2 = N3.frac (3267820466224678141803646314636048684561) (23707287089007166210204037662770619064635166119441) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP1 = N3.frac (57164853417328712169) (4869012948124821552044521) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23707287089007166210204037662770619064635166119441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57164853417328712169 : Int) * (57164853417328712169 : Int) * (23707287089007166210204037662770619064635166119441 : Int) = (3267820466224678141803646314636048684561 : Int) * 4869012948124821552044521 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP1 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (3267820466224678141803646314636048684561) (23707287089007166210204037662770619064635166119441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23707287089007166210204037662770619064635166119441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23707287089007166210204037662770619064635166119441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3267820466224678141803646314636048684561 : Int) * 23707287089007166210204037662770619064635166119441 = (3267820466224678141803646314636048684561 : Int) * 23707287089007166210204037662770619064635166119441 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP1 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 1 q11EdgeS003G021082P01LogP1 q11EdgeS003G021082P01LogP2 q11EdgeS003G021082P01LogP1_exact hBridge19
theorem q11EdgeS003G021082P01LogP3_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P01LogP3 := by
  have hBridge1 : q11EdgeS003G021082P01LogP3 = N3.frac (186804477945880497717564686765601150909198108003628643122809) (115431087801288301111486457855879116044262247984121904002251065223235632761) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP2 = N3.frac (3267820466224678141803646314636048684561) (23707287089007166210204037662770619064635166119441) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (23707287089007166210204037662770619064635166119441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115431087801288301111486457855879116044262247984121904002251065223235632761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3267820466224678141803646314636048684561 : Int) * (57164853417328712169 : Int) * (115431087801288301111486457855879116044262247984121904002251065223235632761 : Int) = (186804477945880497717564686765601150909198108003628643122809 : Int) * 23707287089007166210204037662770619064635166119441 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP2 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (186804477945880497717564686765601150909198108003628643122809) (115431087801288301111486457855879116044262247984121904002251065223235632761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115431087801288301111486457855879116044262247984121904002251065223235632761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115431087801288301111486457855879116044262247984121904002251065223235632761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186804477945880497717564686765601150909198108003628643122809 : Int) * 115431087801288301111486457855879116044262247984121904002251065223235632761 = (186804477945880497717564686765601150909198108003628643122809 : Int) * 115431087801288301111486457855879116044262247984121904002251065223235632761 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP2 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 2 q11EdgeS003G021082P01LogP2 q11EdgeS003G021082P01LogP3 q11EdgeS003G021082P01LogP2_exact hBridge19
theorem q11EdgeS003G021082P01LogP4_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P01LogP4 := by
  have hBridge1 : q11EdgeS003G021082P01LogP4 = N3.frac (10678650599476872816148091428190649867195332469945424720350550645439778479762721) (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP3 = N3.frac (186804477945880497717564686765601150909198108003628643122809) (115431087801288301111486457855879116044262247984121904002251065223235632761) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (115431087801288301111486457855879116044262247984121904002251065223235632761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186804477945880497717564686765601150909198108003628643122809 : Int) * (57164853417328712169 : Int) * (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 : Int) = (10678650599476872816148091428190649867195332469945424720350550645439778479762721 : Int) * 115431087801288301111486457855879116044262247984121904002251065223235632761 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP3 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (10678650599476872816148091428190649867195332469945424720350550645439778479762721) (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10678650599476872816148091428190649867195332469945424720350550645439778479762721 : Int) * 562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 = (10678650599476872816148091428190649867195332469945424720350550645439778479762721 : Int) * 562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP3 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 3 q11EdgeS003G021082P01LogP3 q11EdgeS003G021082P01LogP4 q11EdgeS003G021082P01LogP3_exact hBridge19
theorem q11EdgeS003G021082P01LogP5_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P01LogP5 := by
  have hBridge1 : q11EdgeS003G021082P01LogP5 = N3.frac (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849) (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP4 = N3.frac (10678650599476872816148091428190649867195332469945424720350550645439778479762721) (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10678650599476872816148091428190649867195332469945424720350550645439778479762721 : Int) * (57164853417328712169 : Int) * (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 : Int) = (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849 : Int) * 562035461120605876726294535631111955092645338721510957611167024675983887111183707245733738678152481 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP4 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849) (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849 : Int) * 2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 = (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849 : Int) * 2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP4 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 4 q11EdgeS003G021082P01LogP4 q11EdgeS003G021082P01LogP5 q11EdgeS003G021082P01LogP4_exact hBridge19
theorem q11EdgeS003G021082P01LogP6_exact : (q11EdgeS003G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P01LogP6 := by
  have hBridge1 : q11EdgeS003G021082P01LogP6 = N3.frac (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481) (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121) := rfl
  have hBridge2 : q11EdgeS003G021082P01LogP5 = N3.frac (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849) (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601) := rfl
  have hBridge3 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hInt4 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge8 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge10 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge9.trans hBridge8
  have hInt11 : (2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610443496213964813817204830185565858546762553814376101811519332373252324239593906449029983625251849 : Int) * (57164853417328712169 : Int) * (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 : Int) = (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481 : Int) * 2736557937501534741946352011527378718368010746548133649050115749177253520878809159207929216917975975178180720950760538606601 * 4869012948124821552044521 := rfl
  have hBridge15 : (q11EdgeS003G021082P01LogP5 * (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481) (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481 : Int) * 13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 = (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481 : Int) * 13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 := rfl
  have hBridge19 : (q11EdgeS003G021082P01LogP5 * (q11EdgeS003G021082P01LogY ^ 2)) = q11EdgeS003G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01LogY ^ 2) 5 q11EdgeS003G021082P01LogP5 q11EdgeS003G021082P01LogP6 q11EdgeS003G021082P01LogP5_exact hBridge19
def q11EdgeS003G021082P01LogPositive : QI := ⟨((1531781636803 : Rat) / 1099511627776), ((1531781636805 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P01LogPositive_exact : logPos q11EdgeS003G021082P01LogArgument q11EdgeS003G021082P01LogK = q11EdgeS003G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P01LogArgument q11EdgeS003G021082P01LogK q11EdgeS003G021082P01LogDown q11EdgeS003G021082P01LogUp q11EdgeS003G021082P01LogY q11EdgeS003G021082P01LogH0 q11EdgeS003G021082P01LogP6 q11EdgeS003G021082P01LogPositive
    q11EdgeS003G021082P01LogDown_exact q11EdgeS003G021082P01LogUp_exact q11EdgeS003G021082P01LogY_exact q11EdgeS003G021082P01LogH0_exact q11EdgeS003G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01LogDown = N3.frac (1107072372013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P01LogUp = N3.frac (553536186007) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082P01LogY = N3.frac (7560744237) (2206583999789) := rfl
  have hBridge7 : q11EdgeS003G021082P01LogH0 = N3.frac (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932) (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385) := rfl
  have hBridge8 : q11EdgeS003G021082P01LogP6 = N3.frac (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481) (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1107072372013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107072372012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2206583999789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206583999788 rfl
  have hInt15 : (0 : Int) * 2206583999789 ≤ (7560744237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7560744237 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7560744237 : Int) * (1053578929147062429228852021648207141154909221527176834545811363254391793510260079365313247567837458788927125781728174454253932 : Int) * (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) = (7965840816773283587271263276802481383869225420919758590672145777214756317722792895432454754248281333091105765667175414905531036503589884 : Int) * 2206583999789 * 1053574805938090875649345524438040806571684137421031454884294563433242605538341526295052748513420750443599577566042807363541385 := rfl
  have hBridge21 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0) = N3.frac (7965840816773283587271263276802481383869225420919758590672145777214756317722792895432454754248281333091105765667175414905531036503589884) (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7965840816773283587271263276802481383869225420919758590672145777214756317722792895432454754248281333091105765667175414905531036503589884 : Int) * (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) = (15931681633546567174542526553604962767738450841839517181344291554429512635445585790864909508496562666182211531334350829811062073007179768 : Int) * 1 * 2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) = N3.frac (15931681633546567174542526553604962767738450841839517181344291554429512635445585790864909508496562666182211531334350829811062073007179768) (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29401266693791798330467107066917935871293999906096368565482501270645619389624087307464659627287007485244656562638043614378735494419216029594037322604012746061469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7560744237 : Int) * (34895912980632953255948646012261783782273012054558637594355673588986901195640785338850298184443475941656709051456050481 : Int) * (29401266693791798330467107066917935871293999906096368565482501270645619389624087307464659627287007485244656562638043614378735494419216029594037322604012746061469 : Int) = (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 2206583999789 * 13324336030988728837427321530299821223296852593969685478916780374867695972018817845847078648608319955234431171980087135439454777156428664204056483121 := rfl
  have hBridge31 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) = N3.frac (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997) (29401266693791798330467107066917935871293999906096368565482501270645619389624087307464659627287007485244656562638043614378735494419216029594037322604012746061469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2206583999789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7560744237 : Int) * (7560744237 : Int) * (4869012948124821552044521 : Int) = (57164853417328712169 : Int) * 2206583999789 * 2206583999789 := rfl
  have hBridge36 : (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) = N3.frac (57164853417328712169) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082P01LogY ^ 2) = (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogY) := pow_two q11EdgeS003G021082P01LogY
  have hBridge38 : (q11EdgeS003G021082P01LogY ^ 2) = N3.frac (57164853417328712169) (4869012948124821552044521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4869012948124821552044521 - (57164853417328712169 : Int) * 1) * (4869012948124821552044521 : Int) = (4868955783271404223332352 : Int) * 1 * 4869012948124821552044521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2)) = N3.frac (4868955783271404223332352) (4869012948124821552044521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29401266693791798330467107066917935871293999906096368565482501270645619389624087307464659627287007485244656562638043614378735494419216029594037322604012746061469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4869012948124821552044521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29400921506970826395320204432288600356809021791048948327818629612737838930548793471692243319469109716425645394647016350183209260480268913913993299845920512278528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4868955783271404223332352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 4869012948124821552044521 * (29400921506970826395320204432288600356809021791048948327818629612737838930548793471692243319469109716425645394647016350183209260480268913913993299845920512278528 : Int) = (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 29401266693791798330467107066917935871293999906096368565482501270645619389624087307464659627287007485244656562638043614378735494419216029594037322604012746061469 * (4868955783271404223332352 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))) = N3.frac (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997) (29400921506970826395320204432288600356809021791048948327818629612737838930548793471692243319469109716425645394647016350183209260480268913913993299845920512278528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29400921506970826395320204432288600356809021791048948327818629612737838930548793471692243319469109716425645394647016350183209260480268913913993299845920512278528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * (14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 : Int) = (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 1 * 29400921506970826395320204432288600356809021791048948327818629612737838930548793471692243319469109716425645394647016350183209260480268913913993299845920512278528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2)))) = N3.frac (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997) (14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G021082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G021082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G021082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((553536186007 : Int) * 1099511627776 - (1107072372013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1107072372013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1107072372013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1107072372013 : Int) = (1 : Int) * 1099511627776 * (1107072372013 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) / q11EdgeS003G021082P01LogDown) = N3.frac (1) (1107072372013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15931681633546567174542526553604962767738450841839517181344291554429512635445585790864909508496562666182211531334350829811062073007179768 : Int) * 14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 - (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765) * (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) = (38785326713447685362208904047499637686314876279782969338032866766200432901265876631745452250381352969851946281636703539418476151483713711012048575220515533348323 : Int) * 2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 * 14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) = N3.frac (38785326713447685362208904047499637686314876279782969338032866766200432901265876631745452250381352969851946281636703539418476151483713711012048575220515533348323) (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38785326713447685362208904047499637686314876279782969338032866766200432901265876631745452250381352969851946281636703539418476151483713711012048575220515533348323 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) * (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Int) = (751949708781773193698361060520876007080012827139344846920711891874850351595877755648182169677898459295302269394750525076269721785794317243457988694739603062314613896203097422451 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogK : Rat) * L2.lo)) = N3.frac (751949708781773193698361060520876007080012827139344846920711891874850351595877755648182169677898459295302269394750525076269721785794317243457988694739603062314613896203097422451) (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15931681633546567174542526553604962767738450841839517181344291554429512635445585790864909508496562666182211531334350829811062073007179768 : Int) * 14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 + (263839072963174093942204111305161313067160738652135748770096202816185819883429477272866484203762573778129111193182070133001827997 : Int) * 2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765) * (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) = (38785326713447685362208904047702793772496520332118466503737840977262146670028021158298426326549816051162186979136810732255373333292873126630798769222926940906013 : Int) * 2324801309363792032700898269934577929471746460500423918848568597978192048614801608689652611977481883260507951920389491177037571125132767765 * 14700460753485413197660102216144300178404510895524474163909314806368919465274396735846121659734554858212822697323508175091604630240134456956996649922960256139264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) = N3.frac (38785326713447685362208904047702793772496520332118466503737840977262146670028021158298426326549816051162186979136810732255373333292873126630798769222926940906013) (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1107072372013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38785326713447685362208904047702793772496520332118466503737840977262146670028021158298426326549816051162186979136810732255373333292873126630798769222926940906013 : Int) * 1107072372013 + (1 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) * (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) = (38785326718559977506037622305364602729522820372640473852910616158364615843649221322142427612105142710768849418579432941200532122508851066673406979761749603787293 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 * 1107072372013 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) / q11EdgeS003G021082P01LogDown)) = N3.frac (38785326718559977506037622305364602729522820372640473852910616158364615843649221322142427612105142710768849418579432941200532122508851066673406979761749603787293) (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38785326718559977506037622305364602729522820372640473852910616158364615843649221322142427612105142710768849418579432941200532122508851066673406979761749603787293 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640) * (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Int) = (751949708782260739870994047833006814308616783628839992303807559025511632041796174255064364516420900704176630129207382437358086334283338416027444220121276646517938921803595564429 : Int) * 5659677390091884081099139353215555568685736694776922553105086200452033994130642743300756838997803620411936738469550647410267782642451765928443710220339698613616640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) / q11EdgeS003G021082P01LogDown)) + ((q11EdgeS003G021082P01LogK : Rat) * L2.hi)) = N3.frac (751949708782260739870994047833006814308616783628839992303807559025511632041796174255064364516420900704176630129207382437358086334283338416027444220121276646517938921803595564429) (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1531781636803 : Int) * 539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 ≤ (751949708781773193698361060520876007080012827139344846920711891874850351595877755648182169677898459295302269394750525076269721785794317243457988694739603062314613896203097422451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166541969947371832050903496938421428411948912192927443287173734986042905211567532460174213904066835789161183608510066439419025770555803637599888713021213455217152852208937598976 rfl
  have hInt114 : (751949708781773193698361060520876007080012827139344846920711891874850351595877755648182169677898459295302269394750525076269721785794317243457988694739603062314613896203097422451 : Int) * 1099511627776 < ((1531781636803 : Int)+1) * 539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373206926660206834740930318942883843565069128919678848779885419567564462697925221837154433613881660114992329200246823610540899179324011075729780306710279408782847147791062401023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogK : Rat) * L2.lo))) = N3.frac (1531781636803) 1099511627776 := root129_rdn_cert (1531781636803 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1531781636805 : Int)-1) * 539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 < (751949708782260739870994047833006814308616783628839992303807559025511632041796174255064364516420900704176630129207382437358086334283338416027444220121276646517938921803595564429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162855759227447748653568528016319704233616815697609253976390878340635115054883061338240590563153482899085799135468684072314051537446234054711425939787819640817736814903273979903 rfl
  have hInt118 : (751949708782260739870994047833006814308616783628839992303807559025511632041796174255064364516420900704176630129207382437358086334283338416027444220121276646517938921803595564429 : Int) * 1099511627776 ≤ (1531781636805 : Int) * 539748896607578666791833815881305271977018041112606292067059154553607367909492754297328647517948495904153512808756890049959924949879814713329669019731492864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376893137380130918138265287864985567743401225414997038090668276212972252854609692959088056954795013005067713673288205977645873412433580658618243079943673223182263185096726020096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) / q11EdgeS003G021082P01LogDown)) + ((q11EdgeS003G021082P01LogK : Rat) * L2.hi))) = N3.frac (1531781636805) 1099511627776 := root129_rup_cert (1531781636805 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082P01LogPositive.lo = N3.frac (1531781636803) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G021082P01LogPositive.hi = N3.frac (1531781636805) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1531781636803 : Int) * 1099511627776 = (1531781636803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogK : Rat) * L2.lo))) = q11EdgeS003G021082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1531781636805 : Int) * 1099511627776 = (1531781636805 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P01LogY * q11EdgeS003G021082P01LogP6) / ((1 : Rat) - (q11EdgeS003G021082P01LogY ^ 2))))) + ((q11EdgeS003G021082P01LogUp - q11EdgeS003G021082P01LogDown) / q11EdgeS003G021082P01LogDown)) + ((q11EdgeS003G021082P01LogK : Rat) * L2.hi))) = q11EdgeS003G021082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082P01LogValue : QI := ⟨((1531781636803 : Rat) / 1099511627776), ((1531781636805 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P01LogValue_exact : logI q11EdgeS003G021082P01LogArgument = q11EdgeS003G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P01LogArgument q11EdgeS003G021082P01LogK q11EdgeS003G021082P01LogPositive q11EdgeS003G021082P01LogValue q11EdgeS003G021082P01LogK_exact q11EdgeS003G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01LogArgument = N3.frac (26175607606516694597632116136842114492490529) (6499210362176125376919053274892539006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6499210362176125376919053274892539006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499210362176125376919053274892539006249999 rfl
  have hInt7 : (0 : Int) * 6499210362176125376919053274892539006250000 < (26175607606516694597632116136842114492490529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26175607606516694597632116136842114492490528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P01LogPositive.lo = N3.frac (1531781636803) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082P01LogPositive.hi = N3.frac (1531781636805) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082P01LogValue.lo = N3.frac (1531781636803) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082P01LogValue.hi = N3.frac (1531781636805) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1531781636803 : Int) * 1099511627776 = (1531781636803 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082P01LogPositive.lo = q11EdgeS003G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1531781636805 : Int) * 1099511627776 = (1531781636805 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082P01LogPositive.hi = q11EdgeS003G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P01AtanMagnitude : Rat := ((5052578811050005815023 : Rat) / 804397267925000000000)
def q11EdgeS003G021082P01AtanReduced : Rat := ((804397267925000000000 : Rat) / 5052578811050005815023)
def q11EdgeS003G021082P01AtanRatio : Rat := ((-1834989739350005815023 : Rat) / 21014712512125023260092)
def q11EdgeS003G021082P01AtanDown : Rat := ((-96008572761 : Rat) / 1099511627776)
def q11EdgeS003G021082P01AtanUp : Rat := ((-12001071595 : Rat) / 137438953472)
def q11EdgeS003G021082P01AtanIndex : Nat := 1
theorem q11EdgeS003G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P01AtanArgument = q11EdgeS003G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P01AtanArgument = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt5 : (0 : Int) * 804397267925000000000 ≤ (5052578811050005815023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5052578811050005815023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P01AtanMagnitude = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hInt8 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5052578811050005815023 : Int) * 804397267925000000000 = (5052578811050005815023 : Int) * 804397267925000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P01AtanArgument = q11EdgeS003G021082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P01AtanMagnitude = q11EdgeS003G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P01AtanMagnitude = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt5 : (1 : Int) * 804397267925000000000 < (5052578811050005815023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4248181543125005815022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 804397267925000000000 * (5052578811050005815023 : Int) = (804397267925000000000 : Int) * 1 * (5052578811050005815023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P01AtanMagnitude) = N3.frac (804397267925000000000) (5052578811050005815023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P01AtanReduced = N3.frac (804397267925000000000) (5052578811050005815023) := rfl
  have hInt14 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (804397267925000000000 : Int) * 5052578811050005815023 = (804397267925000000000 : Int) * 5052578811050005815023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P01AtanMagnitude) = q11EdgeS003G021082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P01AtanIndex_exact : atIdx q11EdgeS003G021082P01AtanReduced = q11EdgeS003G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P01AtanReduced = N3.frac (804397267925000000000) (5052578811050005815023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5052578811050005815023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5052578811050005815022 rfl
  have hInt12 : (1 : Int) * 5052578811050005815023 ≤ (804397267925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382599332349994184977 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5052578811050005815023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5052578811050005815022 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (804397267925000000000 : Int) * 8 < (3 : Int) * 5052578811050005815023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8722558289750017445068 rfl
  have hBridge25 : q11EdgeS003G021082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P01AtanIndex]
theorem q11EdgeS003G021082P01AtanRatio_exact : (q11EdgeS003G021082P01AtanReduced - (q11EdgeS003G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P01AtanReduced * ((q11EdgeS003G021082P01AtanIndex : Rat) / 4)) = q11EdgeS003G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P01AtanReduced = N3.frac (804397267925000000000) (5052578811050005815023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20210315244200023260092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((804397267925000000000 : Int) * 4 - (1 : Int) * 5052578811050005815023) * (20210315244200023260092 : Int) = (-1834989739350005815023 : Int) * 5052578811050005815023 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P01AtanReduced - ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1834989739350005815023) (20210315244200023260092) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (804397267925000000000 : Int) * (1 : Int) * (5052578811050005815023 : Int) = (201099316981250000000 : Int) * 5052578811050005815023 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P01AtanReduced * ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (201099316981250000000) (5052578811050005815023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5052578811050005815023 + (201099316981250000000 : Int) * 1) * (5052578811050005815023 : Int) = (5253678128031255815023 : Int) * 1 * 5052578811050005815023 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P01AtanReduced * ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5253678128031255815023) (5052578811050005815023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20210315244200023260092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5052578811050005815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21014712512125023260092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5253678128031255815023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1834989739350005815023 : Int) * 5052578811050005815023 * (21014712512125023260092 : Int) = (-1834989739350005815023 : Int) * 20210315244200023260092 * (5253678128031255815023 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P01AtanReduced - ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P01AtanReduced * ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1834989739350005815023) (21014712512125023260092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P01AtanRatio = N3.frac (-1834989739350005815023) (21014712512125023260092) := rfl
  have hInt35 : (21014712512125023260092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21014712512125023260092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1834989739350005815023 : Int) * 21014712512125023260092 = (-1834989739350005815023 : Int) * 21014712512125023260092 := rfl
  have hBridge38 : ((q11EdgeS003G021082P01AtanReduced - ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P01AtanReduced * ((q11EdgeS003G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P01AtanDown_exact : rdn q11EdgeS003G021082P01AtanRatio = q11EdgeS003G021082P01AtanDown := by
  have hBridge1 : q11EdgeS003G021082P01AtanRatio = N3.frac (-1834989739350005815023) (21014712512125023260092) := rfl
  have hInt2 : 0 < (21014712512125023260092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96008572761 : Int) * 21014712512125023260092 ≤ (-1834989739350005815023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6869536524355924675164 rfl
  have hInt4 : (-1834989739350005815023 : Int) * 1099511627776 < ((-96008572761 : Int)+1) * 21014712512125023260092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14145175987769098584927 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P01AtanRatio) = N3.frac (-96008572761) 1099511627776 := root129_rdn_cert (-96008572761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96008572761 : Int) * 1099511627776 = (-96008572761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P01AtanRatio) = q11EdgeS003G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P01AtanUp_exact : rup q11EdgeS003G021082P01AtanRatio = q11EdgeS003G021082P01AtanUp := by
  have hBridge1 : q11EdgeS003G021082P01AtanRatio = N3.frac (-1834989739350005815023) (21014712512125023260092) := rfl
  have hInt2 : 0 < (21014712512125023260092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96008572760 : Int)-1) * 21014712512125023260092 < (-1834989739350005815023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6869536524355924675163 rfl
  have hInt4 : (-1834989739350005815023 : Int) * 1099511627776 ≤ (-96008572760 : Int) * 21014712512125023260092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14145175987769098584928 rfl
  have hBridge5 : (rup q11EdgeS003G021082P01AtanRatio) = N3.frac (-96008572760) 1099511627776 := root129_rup_cert (-96008572760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P01AtanUp = N3.frac (-12001071595) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96008572760 : Int) * 137438953472 = (-12001071595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P01AtanRatio) = q11EdgeS003G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P01AtanH0 : Rat := ((991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G021082P01AtanH1 : Rat := ((818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G021082P01AtanH2 : Rat := ((135310652292053589527252909618934159810535332215296078009124817719603796077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G021082P01AtanH3 : Rat := ((15981774357523361891952816678709206981897668484135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G021082P01AtanH4 : Rat := ((13215225201368482841299847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P01AtanP1 : Rat := ((9217646043604231163121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P01AtanP2 : Rat := ((84964998585172735828964241658892556510460641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P01AtanP3 : Rat := ((783177283053456566805029608470219463139071787573978417114921220561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P01AtanP4 : Rat := ((7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P01AtanP5 : Rat := ((66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P01AtanP6 : Rat := ((613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P01AtanH6_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 6 0 = q11EdgeS003G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P01AtanH5_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 5 1 = q11EdgeS003G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9217646043604231163121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH6)) = q11EdgeS003G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 5 0 q11EdgeS003G021082P01AtanH6 q11EdgeS003G021082P01AtanH5 q11EdgeS003G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa673190e31fe8e3 : q11EdgeS003G021082P01AtanH4 = N3.frac (13215225201368482841299847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanH4_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 4 2 = q11EdgeS003G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH4 = N3.frac (13215225201368482841299847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa673190e31fe8e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9217646043604231163121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9217646043604231163121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH5) = N3.frac (-9217646043604231163121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9217646043604231163121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215225201368482841299847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH5)) = N3.frac (13215225201368482841299847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215225201368482841299847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215225201368482841299847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH5)) = q11EdgeS003G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 4 1 q11EdgeS003G021082P01AtanH5 q11EdgeS003G021082P01AtanH4 q11EdgeS003G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3937b6ced748c3b9 : q11EdgeS003G021082P01AtanH3 = N3.frac (15981774357523361891952816678709206981897668484135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanH3_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 3 3 = q11EdgeS003G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH3 = N3.frac (15981774357523361891952816678709206981897668484135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3937b6ced748c3b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH4 = N3.frac (13215225201368482841299847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa673190e31fe8e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9217646043604231163121 : Int) * (13215225201368482841299847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13534807588081458326816640167129462045369926943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH4) = N3.frac (-13534807588081458326816640167129462045369926943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13534807588081458326816640167129462045369926943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15981774357523361891952816678709206981897668484135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH4)) = N3.frac (15981774357523361891952816678709206981897668484135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15981774357523361891952816678709206981897668484135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15981774357523361891952816678709206981897668484135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH4)) = q11EdgeS003G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 3 2 q11EdgeS003G021082P01AtanH4 q11EdgeS003G021082P01AtanH3 q11EdgeS003G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd8db2ce93427b79 : q11EdgeS003G021082P01AtanH2 = N3.frac (135310652292053589527252909618934159810535332215296078009124817719603796077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanH2_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 2 4 = q11EdgeS003G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH2 = N3.frac (135310652292053589527252909618934159810535332215296078009124817719603796077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd8db2ce93427b79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH3 = N3.frac (15981774357523361891952816678709206981897668484135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3937b6ced748c3b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9217646043604231163121 : Int) * (15981774357523361891952816678709206981897668484135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-147314339176400770132199587654113181636185568825316353247771955985585335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH3) = N3.frac (-147314339176400770132199587654113181636185568825316353247771955985585335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-147314339176400770132199587654113181636185568825316353247771955985585335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135310652292053589527252909618934159810535332215296078009124817719603796077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH3)) = N3.frac (135310652292053589527252909618934159810535332215296078009124817719603796077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135310652292053589527252909618934159810535332215296078009124817719603796077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135310652292053589527252909618934159810535332215296078009124817719603796077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH3)) = q11EdgeS003G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 2 3 q11EdgeS003G021082P01AtanH3 q11EdgeS003G021082P01AtanH2 q11EdgeS003G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4aef7d5669a33145 : q11EdgeS003G021082P01AtanH1 = N3.frac (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanH1_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 1 5 = q11EdgeS003G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH1 = N3.frac (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aef7d5669a33145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH2 = N3.frac (135310652292053589527252909618934159810535332215296078009124817719603796077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd8db2ce93427b79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9217646043604231163121 : Int) * (135310652292053589527252909618934159810535332215296078009124817719603796077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1247245698757355562666917767994920226162090710972652974308343184749045253098921285857892606876317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH2) = N3.frac (-1247245698757355562666917767994920226162090710972652974308343184749045253098921285857892606876317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1247245698757355562666917767994920226162090710972652974308343184749045253098921285857892606876317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH2)) = N3.frac (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH2)) = q11EdgeS003G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 1 4 q11EdgeS003G021082P01AtanH2 q11EdgeS003G021082P01AtanH1 q11EdgeS003G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ecd40ac89f7e664 : q11EdgeS003G021082P01AtanH0 = N3.frac (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanH0_exact : hsum (-q11EdgeS003G021082P01AtanDown ^ 2) 0 6 = q11EdgeS003G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge8 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (-9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P01AtanH0 = N3.frac (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ecd40ac89f7e664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P01AtanH1 = N3.frac (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aef7d5669a33145
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9217646043604231163121 : Int) * (818613271733278315034082603571292803443554968974393357506685989457307458666249847901266725649952809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2515229128478056087105768302973171856789645144230053584373828407878777021917749199159759955106475282474770325826943718963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH1) = N3.frac (-2515229128478056087105768302973171856789645144230053584373828407878777021917749199159759955106475282474770325826943718963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2515229128478056087105768302973171856789645144230053584373828407878777021917749199159759955106475282474770325826943718963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH1)) = N3.frac (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P01AtanDown ^ 2)) * q11EdgeS003G021082P01AtanH1)) = q11EdgeS003G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P01AtanDown ^ 2) 0 5 q11EdgeS003G021082P01AtanH1 q11EdgeS003G021082P01AtanH0 q11EdgeS003G021082P01AtanH1_exact hBridge33
theorem q11EdgeS003G021082P01AtanP0_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01a113de81c80195 : q11EdgeS003G021082P01AtanP1 = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP1_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP1 = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01a113de81c80195
  have hBridge2 : q11EdgeS003G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP0 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9217646043604231163121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9217646043604231163121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP0 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 0 q11EdgeS003G021082P01AtanP0 q11EdgeS003G021082P01AtanP1 q11EdgeS003G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82a36a9140e640c1 : q11EdgeS003G021082P01AtanP2 = N3.frac (84964998585172735828964241658892556510460641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP2_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP2 = N3.frac (84964998585172735828964241658892556510460641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82a36a9140e640c1
  have hBridge2 : q11EdgeS003G021082P01AtanP1 = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01a113de81c80195
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9217646043604231163121 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (84964998585172735828964241658892556510460641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP1 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (84964998585172735828964241658892556510460641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84964998585172735828964241658892556510460641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (84964998585172735828964241658892556510460641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP1 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 1 q11EdgeS003G021082P01AtanP1 q11EdgeS003G021082P01AtanP2 q11EdgeS003G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc0035458d933ea0 : q11EdgeS003G021082P01AtanP3 = N3.frac (783177283053456566805029608470219463139071787573978417114921220561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP3_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP3 = N3.frac (783177283053456566805029608470219463139071787573978417114921220561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc0035458d933ea0
  have hBridge2 : q11EdgeS003G021082P01AtanP2 = N3.frac (84964998585172735828964241658892556510460641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82a36a9140e640c1
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84964998585172735828964241658892556510460641 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (783177283053456566805029608470219463139071787573978417114921220561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP2 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (783177283053456566805029608470219463139071787573978417114921220561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (783177283053456566805029608470219463139071787573978417114921220561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (783177283053456566805029608470219463139071787573978417114921220561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP2 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 2 q11EdgeS003G021082P01AtanP2 q11EdgeS003G021082P01AtanP3 q11EdgeS003G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8e8019c5c368c74 : q11EdgeS003G021082P01AtanP4 = N3.frac (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP4_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP4 = N3.frac (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e8019c5c368c74
  have hBridge2 : q11EdgeS003G021082P01AtanP3 = N3.frac (783177283053456566805029608470219463139071787573978417114921220561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc0035458d933ea0
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (783177283053456566805029608470219463139071787573978417114921220561 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP3 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP3 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 3 q11EdgeS003G021082P01AtanP3 q11EdgeS003G021082P01AtanP4 q11EdgeS003G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_187a7992ec0a363b : q11EdgeS003G021082P01AtanP5 = N3.frac (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP5_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP5 = N3.frac (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_187a7992ec0a363b
  have hBridge2 : q11EdgeS003G021082P01AtanP4 = N3.frac (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e8019c5c368c74
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7219050984578405001152081026793416196904253361126872258272898678767531232346858010130881 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP4 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP4 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 4 q11EdgeS003G021082P01AtanP4 q11EdgeS003G021082P01AtanP5 q11EdgeS003G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d68901feea0b28b2 : q11EdgeS003G021082P01AtanP6 = N3.frac (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanP6_exact : (q11EdgeS003G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P01AtanP6 = N3.frac (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d68901feea0b28b2
  have hBridge2 : q11EdgeS003G021082P01AtanP5 = N3.frac (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_187a7992ec0a363b
  have hBridge3 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96008572761 : Int) * (-96008572761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9217646043604231163121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P01AtanDown ^ 2) = (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanDown) := pow_two q11EdgeS003G021082P01AtanDown
  have hBridge10 : (q11EdgeS003G021082P01AtanDown ^ 2) = N3.frac (9217646043604231163121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66542656746576364455162500005502835049675621677701061460301422192346483864024818883856405675725100828070439601 : Int) * (9217646043604231163121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P01AtanP5 * (q11EdgeS003G021082P01AtanDown ^ 2)) = N3.frac (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P01AtanP5 * (q11EdgeS003G021082P01AtanDown ^ 2)) = q11EdgeS003G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P01AtanDown ^ 2) 5 q11EdgeS003G021082P01AtanP5 q11EdgeS003G021082P01AtanP6 q11EdgeS003G021082P01AtanP5_exact hBridge19
def q11EdgeS003G021082P01AtanSeries : QI := ⟨((-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081 : Rat) / (5005 * 2 ^ 520)), ((-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G021082P01AtanShifted : QI := ⟨((258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P01AtanPositive : QI := ⟨((2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P01AtanValue : QI := ⟨((776758804841 : Rat) / 549755813888), ((388379402421 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d906f710d82a3603 : q11EdgeS003G021082P01AtanSeries.lo = N3.frac (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8df2907805058c50 : q11EdgeS003G021082P01AtanSeries.hi = N3.frac (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanSeries_exact : atser q11EdgeS003G021082P01AtanRatio = q11EdgeS003G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P01AtanRatio q11EdgeS003G021082P01AtanDown q11EdgeS003G021082P01AtanUp q11EdgeS003G021082P01AtanH0 q11EdgeS003G021082P01AtanP6 q11EdgeS003G021082P01AtanSeries
    q11EdgeS003G021082P01AtanDown_exact q11EdgeS003G021082P01AtanUp_exact q11EdgeS003G021082P01AtanH0_exact q11EdgeS003G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01AtanDown = N3.frac (-96008572761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P01AtanUp = N3.frac (-12001071595) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G021082P01AtanH0 = N3.frac (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ecd40ac89f7e664
  have hBridge7 : q11EdgeS003G021082P01AtanP6 = N3.frac (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d68901feea0b28b2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-96008572761 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96008572760 rfl
  have hBridge11 : q11EdgeS003G021082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-96008572761 : Int) * (991650973934981750930423112918186399760147085095020998855430023860270557454566110733253701057746589820347950883680841230797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-95206994684553209917410706885121818001532714367407382167434451165732751912522741394018371020275206131466498160753126292808662568520517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) = N3.frac (-95206994684553209917410706885121818001532714367407382167434451165732751912522741394018371020275206131466498160753126292808662568520517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P01AtanDown) = N3.frac (96008572761) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-96008572761) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (96008572761 : Int) * (613366656690994026500599763527101124552311349513554717206523279614049186972723719567965049079654137815029314541828150809230009154721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) = N3.frac (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat)) = N3.frac (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-95206994684553209917410706885121818001532714367407382167434451165732751912522741394018371020275206131466498160753126292808662568520517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) - (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat))) = N3.frac (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-95206994684553209917410706885121818001532714367407382167434451165732751912522741394018371020275206131466498160753126292808662568520517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (58888457288088607486699194606731082311985507750498220022677268954665789365303638552491531899268910375128963504537063394926040364315727235154681 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1496276523066876050674133601668455827716158318196739541584550688256308848255969325306641989606058321592454091771560735331563741381506690354633377673770999416711 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) + (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat))) = N3.frac (-1496276523066876050674133601668455827716158318196739541584550688256308848255969325306641989606058321592454091771560735331563741381506690354633377673770999416711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12001071595 : Int) * 1099511627776 - (-96008572761 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G021082P01AtanUp - q11EdgeS003G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1496276523066876050674133601668455827716158318196739541584550688256308848255969325306641989606058321592454091771560735331563741381506690354633377673770999416711 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) + (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P01AtanUp - q11EdgeS003G021082P01AtanDown)) = N3.frac (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P01AtanSeries.lo = N3.frac (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d906f710d82a3603
  have hBridge53 : q11EdgeS003G021082P01AtanSeries.hi = N3.frac (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df2907805058c50
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) - (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat))) = q11EdgeS003G021082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P01AtanDown * q11EdgeS003G021082P01AtanH0) + (((-q11EdgeS003G021082P01AtanDown) * q11EdgeS003G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P01AtanUp - q11EdgeS003G021082P01AtanDown)) = q11EdgeS003G021082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c037aa9aa2d0d38b : q11EdgeS003G021082P01AtanShifted.lo = N3.frac (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_294cf08f018b9545 : q11EdgeS003G021082P01AtanShifted.hi = N3.frac (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanShifted_exact : atanS q11EdgeS003G021082P01AtanReduced = q11EdgeS003G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P01AtanReduced q11EdgeS003G021082P01AtanRatio q11EdgeS003G021082P01AtanIndex q11EdgeS003G021082P01AtanSeries q11EdgeS003G021082P01AtanShifted
    q11EdgeS003G021082P01AtanIndex_exact q11EdgeS003G021082P01AtanRatio_exact q11EdgeS003G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P01AtanSeries.lo = N3.frac (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d906f710d82a3603
  have hBridge9 : q11EdgeS003G021082P01AtanSeries.hi = N3.frac (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df2907805058c50
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1496276523066921394786245429896220586096005501130119770425518571885726309753064417964453273407743740072016528832549584633462234920320783405713900783742068521081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P01AtanSeries.lo) = N3.frac (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1496276523051251699179802060550390933581043520836467807880512507646258767673044339753849062677356189546621314455905801541301101233914973236358539805813017085831 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P01AtanSeries.hi) = N3.frac (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P01AtanShifted.lo = N3.frac (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c037aa9aa2d0d38b
  have hBridge21 : q11EdgeS003G021082P01AtanShifted.hi = N3.frac (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294cf08f018b9545
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P01AtanSeries.lo) = q11EdgeS003G021082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P01AtanSeries.hi) = q11EdgeS003G021082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a584645f00d6ae7e : q11EdgeS003G021082P01AtanPositive.lo = N3.frac (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7832f69c052b0d5 : q11EdgeS003G021082P01AtanPositive.hi = N3.frac (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P01AtanPositive_exact : atanP q11EdgeS003G021082P01AtanMagnitude = q11EdgeS003G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P01AtanMagnitude q11EdgeS003G021082P01AtanReduced q11EdgeS003G021082P01AtanShifted q11EdgeS003G021082P01AtanPositive
    q11EdgeS003G021082P01AtanReduced_exact q11EdgeS003G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01AtanMagnitude = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt7 : (1 : Int) * 804397267925000000000 < (5052578811050005815023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4248181543125005815022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P01AtanShifted.lo = N3.frac (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c037aa9aa2d0d38b
  have hBridge24 : q11EdgeS003G021082P01AtanShifted.hi = N3.frac (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294cf08f018b9545
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (258660333907159916002597720109543014312956619116591349087721342584156596192048452772062225425294729959975317190792526917950374085361994091279629546193314339401861178170455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P01AtanShifted.hi) = N3.frac (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (258660333905665537374744166181665268289926681964391190434706245164733990138310872680220732356285633903392997418248203650984269413414498453020585230104863598823025403596458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P01AtanShifted.lo) = N3.frac (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P01AtanPositive.lo = N3.frac (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a584645f00d6ae7e
  have hBridge46 : q11EdgeS003G021082P01AtanPositive.hi = N3.frac (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7832f69c052b0d5
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P01AtanShifted.hi) = q11EdgeS003G021082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P01AtanShifted.lo) = q11EdgeS003G021082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P01AtanValue_exact : atanI q11EdgeS003G021082P01AtanArgument = q11EdgeS003G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P01AtanArgument q11EdgeS003G021082P01AtanMagnitude q11EdgeS003G021082P01AtanPositive q11EdgeS003G021082P01AtanValue
    q11EdgeS003G021082P01AtanMagnitude_exact q11EdgeS003G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01AtanArgument = N3.frac (5052578811050005815023) (804397267925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt7 : (0 : Int) * 804397267925000000000 ≤ (5052578811050005815023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5052578811050005815023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P01AtanPositive.lo = N3.frac (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a584645f00d6ae7e
  have hBridge10 : q11EdgeS003G021082P01AtanPositive.hi = N3.frac (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7832f69c052b0d5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1553517609682 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 477510670728299865044337955939499456052909920968796348315587906457916653176773550629703449938150852598021611994371928031352363326364701859746811569012510230328577462766665728 rfl
  have hInt13 : (2314825552588450853994398794097723480901424804653622712899810027046134198717362841962227324319137197982988774586746705794297316521274905398398567340319457232096463236512434903 : Int) * 1099511627776 < ((1553517609682 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1160821328523719140897263487322713919631519423075757578820799423274198311923766064089373231270964178055997173411471887508760873574850937363444116489470177769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P01AtanPositive.lo) = N3.frac (1553517609682) 1099511627776 := root129_rdn_cert (1553517609682 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1553517609684 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 482265358108032687965674705971540754550390558723457385952204256390512759968944394099358589630924287976351270972921732450537371690673890016188610455753288579257458715938258943 rfl
  have hInt17 : (2314825552589945232630444008021861321954162749022133938431247271185779574406782358702729392213648992113166477765336604214533515120251620114358177840913986168791253651378844969 : Int) * 1099511627776 ≤ (1553517609684 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1156066641143986317975926737290672621134038785321096541184183073341602205131595220619718091578190742677667514432922083089575865210541749207002317602729399420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G021082P01AtanPositive.hi) = N3.frac (1553517609684) 1099511627776 := root129_rup_cert (1553517609684 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P01AtanValue.lo = N3.frac (776758804841) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G021082P01AtanValue.hi = N3.frac (388379402421) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1553517609682 : Int) * 549755813888 = (776758804841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P01AtanPositive.lo) = q11EdgeS003G021082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1553517609684 : Int) * 274877906944 = (388379402421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P01AtanPositive.hi) = q11EdgeS003G021082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P01 : EV := ⟨⟨((-171023702093 : Rat) / 1099511627776), ((-171023702089 : Rat) / 1099511627776)⟩, ⟨((1531781636803 : Rat) / 2199023255552), ((1531781636805 : Rat) / 2199023255552)⟩, ⟨((776758804841 : Rat) / 549755813888), ((388379402421 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G021082P01AtU_exact : edge q11EdgeS003G021082P01U q11EdgeS003G021082Y = q11EdgeS003G021082P01 := by
  refine q11Edge082_exact q11EdgeS003G021082P01U q11EdgeS003G021082Y q11EdgeS003G021082P01LogArgument q11EdgeS003G021082P01AtanArgument q11EdgeS003G021082P01LogValue q11EdgeS003G021082P01AtanValue q11EdgeS003G021082P01
    q11EdgeS003G021082P01LogArgument_exact q11EdgeS003G021082P01AtanArgument_exact q11EdgeS003G021082P01LogValue_exact q11EdgeS003G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P01U = N3.frac (5052578811050005815023) (2549354891374703322500) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (2549354891374703322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2549354891374703322499 rfl
  have hInt18 : (0 : Int) * 2549354891374703322500 ≤ (5052578811050005815023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5052578811050005815023 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P01LogValue.lo = N3.frac (1531781636803) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082P01LogValue.hi = N3.frac (1531781636805) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1531781636803 : Int) * (2199023255552 : Int) = (1531781636803 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) = N3.frac (1531781636803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1531781636805 : Int) * (2199023255552 : Int) = (1531781636805 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) = N3.frac (1531781636805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P01AtanValue.lo = N3.frac (776758804841) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G021082P01AtanValue.hi = N3.frac (388379402421) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1531781636803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-667241618749 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-667241618749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5052578811050005815023 : Int) * (-667241618749 : Int) * (5606090692788215424942100971520000 : Int) = (-3371290864741903688401809582666227 : Int) * 2549354891374703322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3371290864741903688401809582666227) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (776758804841 : Int) * (4379758353740793300736016384 : Int) = (1952570813908714575077890625 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.lo) = N3.frac (1952570813908714575077890625) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3371290864741903688401809582666227 : Int) * 4379758353740793300736016384 + (1952570813908714575077890625 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (-872000222938749032302109582666227 : Int) * 5606090692788215424942100971520000 * 4379758353740793300736016384 := rfl
  have hBridge57 : ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.lo)) = N3.frac (-872000222938749032302109582666227) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1531781636805 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-667241618747 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-667241618747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5052578811050005815023 : Int) * (-667241618747 : Int) * (5606090692788215424942100971520000 : Int) = (-3371290864731798530779709571036181 : Int) * 2549354891374703322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3371290864731798530779709571036181) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (388379402421 : Int) * (2189879176870396650368008192 : Int) = (976285406955614158270078125 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.hi) = N3.frac (976285406955614158270078125) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3371290864731798530779709571036181 : Int) * 2189879176870396650368008192 + (976285406955614158270078125 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (-872000222925426285608309571036181 : Int) * 5606090692788215424942100971520000 * 2189879176870396650368008192 := rfl
  have hBridge77 : ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.hi)) = N3.frac (-872000222925426285608309571036181) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-171023702093 : Int) * 5606090692788215424942100971520000 ≤ (-872000222938749032302109582666227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5332895524767966490691074521038848 rfl
  have hInt80 : (-872000222938749032302109582666227 : Int) * 1099511627776 < ((-171023702093 : Int)+1) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273195168020248934251026450481151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.lo))) = N3.frac (-171023702093) 1099511627776 := root129_rdn_cert (-171023702093 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-171023702089 : Int)-1) * 5606090692788215424942100971520000 < (-872000222925426285608309571036181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163138350150693250224380176236543 rfl
  have hInt84 : (-872000222925426285608309571036181 : Int) * 1099511627776 ≤ (-171023702089 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2442952342637522174717720795283456 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.hi))) = N3.frac (-171023702089) 1099511627776 := root129_rup_cert (-171023702089 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P01.g.lo = N3.frac (-171023702093) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-171023702093 : Int) * 1099511627776 = (-171023702093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.lo))) = q11EdgeS003G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P01.g.hi = N3.frac (-171023702089) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-171023702089 : Int) * 1099511627776 = (-171023702089 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P01AtanValue.hi))) = q11EdgeS003G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P01.l.lo = N3.frac (1531781636803) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1531781636803 : Int) * 2199023255552 = (1531781636803 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.lo) = q11EdgeS003G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P01.l.hi = N3.frac (1531781636805) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1531781636805 : Int) * 2199023255552 = (1531781636805 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P01LogValue.hi) = q11EdgeS003G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P01.a.lo = N3.frac (776758804841) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (776758804841 : Int) * 549755813888 = (776758804841 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G021082P01AtanValue.lo = q11EdgeS003G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P01.a.hi = N3.frac (388379402421) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (388379402421 : Int) * 274877906944 = (388379402421 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G021082P01AtanValue.hi = q11EdgeS003G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P01_exact : edge (q11EdgeS003G021082X - pinnedEdge 1) q11EdgeS003G021082Y = q11EdgeS003G021082P01 := by
  rw [q11EdgeS003G021082P01U_exact]
  exact q11EdgeS003G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
