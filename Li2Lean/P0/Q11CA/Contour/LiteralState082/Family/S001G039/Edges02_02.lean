/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082P02U : Rat := ((9519882626498019013189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082P02LogArgument : Rat := ((91116820392875093609401774846125745355949721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082P02AtanArgument : Rat := ((9519882626498019013189 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082P02U_exact : q11EdgeS001G039082X - pinnedEdge 2 = q11EdgeS001G039082P02U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (16 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (9519882626498019013189 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 2) = N3.frac (9519882626498019013189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P02U = N3.frac (9519882626498019013189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9519882626498019013189 : Int) * 5018636378809567805000 = (9519882626498019013189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 2) = q11EdgeS001G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P02LogArgument_exact : q11EdgeS001G039082P02U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P02LogArgument := by
  have hBridge1 : q11EdgeS001G039082P02U = N3.frac (9519882626498019013189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9519882626498019013189 : Int) * (9519882626498019013189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (90628165222298820978399274846125745355949721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082P02U * q11EdgeS001G039082P02U) = N3.frac (90628165222298820978399274846125745355949721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02U ^ 2) = (q11EdgeS001G039082P02U * q11EdgeS001G039082P02U) := pow_two q11EdgeS001G039082P02U
  have hBridge8 : (q11EdgeS001G039082P02U ^ 2) = N3.frac (90628165222298820978399274846125745355949721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90628165222298820978399274846125745355949721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P02U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P02LogArgument = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 = (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P02U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P02AtanArgument_exact : q11EdgeS001G039082P02U / q11EdgeS001G039082Y = q11EdgeS001G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P02U = N3.frac (9519882626498019013189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9519882626498019013189 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (9519882626498019013189 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P02U / q11EdgeS001G039082Y) = N3.frac (9519882626498019013189) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P02AtanArgument = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9519882626498019013189 : Int) * 699038747550000000000 = (9519882626498019013189 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P02U / q11EdgeS001G039082Y) = q11EdgeS001G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P02LogK : Int := 2
def q11EdgeS001G039082P02LogDown : Rat := ((994413314817 : Rat) / 1099511627776)
def q11EdgeS001G039082P02LogUp : Rat := ((497206657409 : Rat) / 549755813888)
def q11EdgeS001G039082P02LogY : Rat := ((-105098312959 : Rat) / 2093924942593)
theorem q11EdgeS001G039082P02LogK_exact : logRed q11EdgeS001G039082P02LogArgument = q11EdgeS001G039082P02LogK := by
  have hBridge1 : q11EdgeS001G039082P02LogArgument = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11116452009596437526339040309239550451440681 : Int) * 91116820392875093609401774846125745355949721 + (-40215483356832460331404717006946948183646218 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P02LogArgument.num = (91116820392875093609401774846125745355949721 : Int) ∧ q11EdgeS001G039082P02LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (11116452009596437526339040309239550451440681) (-40215483356832460331404717006946948183646218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91116820392875093609401774846125745355949721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91116820392875093609401774846125745355949721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91116820392875093609401774846125745355949721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91116820392875093609401774846125745355949721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P02LogArgument / pow2z (2 : Int)) = N3.frac (91116820392875093609401774846125745355949721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100746844410843247031666482443570072100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100746844410843247031666482443570072099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91116820392875093609401774846125745355949721 : Int) * 3 ≤ (4 : Int) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129636916464747707298460605235903052332150837 rfl
  have hBridge42 : (q11EdgeS001G039082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100746844410843247031666482443570072100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100746844410843247031666482443570072099999999 rfl
  have hInt45 : (2 : Int) * 100746844410843247031666482443570072100000000 ≤ (91116820392875093609401774846125745355949721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71856772356938786764872359651237091867849163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91116820392875093609401774846125745355949721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G039082P02LogDown_exact : rdn (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK) = q11EdgeS001G039082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogArgument = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91116820392875093609401774846125745355949721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK) = N3.frac (91116820392875093609401774846125745355949721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994413314817 : Int) * 100746844410843247031666482443570072100000000 ≤ (91116820392875093609401774846125745355949721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4343308182658024342320658924861957423050496 rfl
  have hInt18 : (91116820392875093609401774846125745355949721 : Int) * 1099511627776 < ((994413314817 : Int)+1) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96403536228185222689345823518708114676949503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK)) = N3.frac (994413314817) 1099511627776 := root129_rdn_cert (994413314817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P02LogDown = N3.frac (994413314817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994413314817 : Int) * 1099511627776 = (994413314817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK)) = q11EdgeS001G039082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P02LogUp_exact : rup (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK) = q11EdgeS001G039082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogArgument = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91116820392875093609401774846125745355949721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (91116820392875093609401774846125745355949721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK) = N3.frac (91116820392875093609401774846125745355949721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100746844410843247031666482443570072100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994413314818 : Int)-1) * 100746844410843247031666482443570072100000000 < (91116820392875093609401774846125745355949721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4343308182658024342320658924861957423050495 rfl
  have hInt18 : (91116820392875093609401774846125745355949721 : Int) * 1099511627776 ≤ (994413314818 : Int) * 100746844410843247031666482443570072100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96403536228185222689345823518708114676949504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK)) = N3.frac (994413314818) 1099511627776 := root129_rup_cert (994413314818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P02LogUp = N3.frac (497206657409) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994413314818 : Int) * 549755813888 = (497206657409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P02LogArgument / pow2z q11EdgeS001G039082P02LogK)) = q11EdgeS001G039082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P02LogY_exact : logCoordinate q11EdgeS001G039082P02LogDown = q11EdgeS001G039082P02LogY := by
  have hBridge1 : q11EdgeS001G039082P02LogDown = N3.frac (994413314817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((994413314817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105098312959 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P02LogDown - (1 : Rat)) = N3.frac (-105098312959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((994413314817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093924942593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P02LogDown + (1 : Rat)) = N3.frac (2093924942593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105098312959 : Int) * 1099511627776 * (2093924942593 : Int) = (-105098312959 : Int) * 1099511627776 * (2093924942593 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P02LogDown - (1 : Rat)) / (q11EdgeS001G039082P02LogDown + (1 : Rat))) = N3.frac (-105098312959) (2093924942593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P02LogDown = ((q11EdgeS001G039082P02LogDown - (1 : Rat)) / (q11EdgeS001G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P02LogDown = N3.frac (-105098312959) (2093924942593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt23 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105098312959 : Int) * 2093924942593 = (-105098312959 : Int) * 2093924942593 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P02LogDown = q11EdgeS001G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P02LogH0 : Rat := ((5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092 : Rat) / 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785)
def q11EdgeS001G039082P02LogH1 : Rat := ((427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347 : Rat) / 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465)
def q11EdgeS001G039082P02LogH2 : Rat := ((58517022367273247878094844058236454006106469927019109856363290467341066094432 : Rat) / 292058533471617205499280655807772477335253973380098067170645273156906874875785)
def q11EdgeS001G039082P02LogH3 : Rat := ((1906915782931217195456322845994964716048582658569455 : Rat) / 13322252951277067309635143045343642113863580565274293)
def q11EdgeS001G039082P02LogH4 : Rat := ((48329149215825532967221268 : Rat) / 434067644856096736210801251)
def q11EdgeS001G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P02LogP1 : Rat := ((11045655386827907335681 : Rat) / 4384521665213098345563649)
def q11EdgeS001G039082P02LogP2 : Rat := ((122006502924560367239632925812206412015733761 : Rat) / 19224030232723040850844362258793134363439510195201)
def q11EdgeS001G039082P02LogP3 : Rat := ((1347641786256705050854618287840147591502951277451657428721751626241 : Rat) / 84288177048085773592865990132113269072223368940865243050691276524359848449)
def q11EdgeS001G039082P02LogP4 : Rat := ((14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121 : Rat) / 369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401)
def q11EdgeS001G039082P02LogP5 : Rat := ((164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401 : Rat) / 1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249)
def q11EdgeS001G039082P02LogP6 : Rat := ((1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081 : Rat) / 7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601)
theorem q11EdgeS001G039082P02LogH6_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 6 0 = q11EdgeS001G039082P02LogH6 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P02LogH5_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 5 1 = q11EdgeS001G039082P02LogH5 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4384521665213098345563649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH6)) = q11EdgeS001G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 5 0 q11EdgeS001G039082P02LogH6 q11EdgeS001G039082P02LogH5 q11EdgeS001G039082P02LogH6_exact hBridge32
theorem q11EdgeS001G039082P02LogH4_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 4 2 = q11EdgeS001G039082P02LogH4 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH4 = N3.frac (48329149215825532967221268) (434067644856096736210801251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48229738317344081801200139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (1 : Int) * (48229738317344081801200139 : Int) = (11045655386827907335681 : Int) * 4384521665213098345563649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH5) = N3.frac (11045655386827907335681) (48229738317344081801200139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48229738317344081801200139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434067644856096736210801251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48229738317344081801200139 + (11045655386827907335681 : Int) * 9) * (434067644856096736210801251 : Int) = (48329149215825532967221268 : Int) * 9 * 48229738317344081801200139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH5)) = N3.frac (48329149215825532967221268) (434067644856096736210801251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434067644856096736210801251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434067644856096736210801251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48329149215825532967221268 : Int) * 434067644856096736210801251 = (48329149215825532967221268 : Int) * 434067644856096736210801251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH5)) = q11EdgeS001G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 4 1 q11EdgeS001G039082P02LogH5 q11EdgeS001G039082P02LogH4 q11EdgeS001G039082P02LogH5_exact hBridge32
theorem q11EdgeS001G039082P02LogH3_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 3 3 = q11EdgeS001G039082P02LogH3 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH3 = N3.frac (1906915782931217195456322845994964716048582658569455) (13322252951277067309635143045343642113863580565274293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH4 = N3.frac (48329149215825532967221268) (434067644856096736210801251) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434067644856096736210801251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1903178993039581044233591863620520301980511509324899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (48329149215825532967221268 : Int) * (1903178993039581044233591863620520301980511509324899 : Int) = (533827127376593031818711767777773438295878463508 : Int) * 4384521665213098345563649 * 434067644856096736210801251 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH4) = N3.frac (533827127376593031818711767777773438295878463508) (1903178993039581044233591863620520301980511509324899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1903178993039581044233591863620520301980511509324899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13322252951277067309635143045343642113863580565274293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1903178993039581044233591863620520301980511509324899 + (533827127376593031818711767777773438295878463508 : Int) * 7) * (13322252951277067309635143045343642113863580565274293 : Int) = (1906915782931217195456322845994964716048582658569455 : Int) * 7 * 1903178993039581044233591863620520301980511509324899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH4)) = N3.frac (1906915782931217195456322845994964716048582658569455) (13322252951277067309635143045343642113863580565274293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13322252951277067309635143045343642113863580565274293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13322252951277067309635143045343642113863580565274293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1906915782931217195456322845994964716048582658569455 : Int) * 13322252951277067309635143045343642113863580565274293 = (1906915782931217195456322845994964716048582658569455 : Int) * 13322252951277067309635143045343642113863580565274293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH4)) = q11EdgeS001G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 3 2 q11EdgeS001G039082P02LogH4 q11EdgeS001G039082P02LogH3 q11EdgeS001G039082P02LogH4_exact hBridge32
theorem q11EdgeS001G039082P02LogH2_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 2 4 = q11EdgeS001G039082P02LogH2 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH2 = N3.frac (58517022367273247878094844058236454006106469927019109856363290467341066094432) (292058533471617205499280655807772477335253973380098067170645273156906874875785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH3 = N3.frac (1906915782931217195456322845994964716048582658569455) (13322252951277067309635143045343642113863580565274293) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13322252951277067309635143045343642113863580565274293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58411706694323441099856131161554495467050794676019613434129054631381374975157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (1906915782931217195456322845994964716048582658569455 : Int) * (58411706694323441099856131161554495467050794676019613434129054631381374975157 : Int) = (21063134589961355647742579336391707811135050199899284446847167191938223855 : Int) * 4384521665213098345563649 * 13322252951277067309635143045343642113863580565274293 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH3) = N3.frac (21063134589961355647742579336391707811135050199899284446847167191938223855) (58411706694323441099856131161554495467050794676019613434129054631381374975157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58411706694323441099856131161554495467050794676019613434129054631381374975157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292058533471617205499280655807772477335253973380098067170645273156906874875785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58411706694323441099856131161554495467050794676019613434129054631381374975157 + (21063134589961355647742579336391707811135050199899284446847167191938223855 : Int) * 5) * (292058533471617205499280655807772477335253973380098067170645273156906874875785 : Int) = (58517022367273247878094844058236454006106469927019109856363290467341066094432 : Int) * 5 * 58411706694323441099856131161554495467050794676019613434129054631381374975157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH3)) = N3.frac (58517022367273247878094844058236454006106469927019109856363290467341066094432) (292058533471617205499280655807772477335253973380098067170645273156906874875785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292058533471617205499280655807772477335253973380098067170645273156906874875785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292058533471617205499280655807772477335253973380098067170645273156906874875785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58517022367273247878094844058236454006106469927019109856363290467341066094432 : Int) * 292058533471617205499280655807772477335253973380098067170645273156906874875785 = (58517022367273247878094844058236454006106469927019109856363290467341066094432 : Int) * 292058533471617205499280655807772477335253973380098067170645273156906874875785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH3)) = q11EdgeS001G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 2 3 q11EdgeS001G039082P02LogH3 q11EdgeS001G039082P02LogH2 q11EdgeS001G039082P02LogH3_exact hBridge32
theorem q11EdgeS001G039082P02LogH1_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 1 5 = q11EdgeS001G039082P02LogH1 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH1 = N3.frac (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347) (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH2 = N3.frac (58517022367273247878094844058236454006106469927019109856363290467341066094432) (292058533471617205499280655807772477335253973380098067170645273156906874875785) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292058533471617205499280655807772477335253973380098067170645273156906874875785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (58517022367273247878094844058236454006106469927019109856363290467341066094432 : Int) * (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) = (646358863332200892638466063790350574880568922678530364131559407478822282219775452785311321469028192 : Int) * 4384521665213098345563649 * 292058533471617205499280655807772477335253973380098067170645273156906874875785 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH2) = N3.frac (646358863332200892638466063790350574880568922678530364131559407478822282219775452785311321469028192) (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 + (646358863332200892638466063790350574880568922678530364131559407478822282219775452785311321469028192 : Int) * 3) * (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) = (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347 : Int) * 3 * 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH2)) = N3.frac (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347) (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347 : Int) * 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 = (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347 : Int) * 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH2)) = q11EdgeS001G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 1 4 q11EdgeS001G039082P02LogH2 q11EdgeS001G039082P02LogH1 q11EdgeS001G039082P02LogH2_exact hBridge32
theorem q11EdgeS001G039082P02LogH0_exact : hsum (q11EdgeS001G039082P02LogY ^ 2) 0 6 = q11EdgeS001G039082P02LogH0 := by
  have hBridge1 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt2 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge6 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge8 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P02LogH0 = N3.frac (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092) (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P02LogH1 = N3.frac (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347) (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465) := rfl
  have hInt19 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11045655386827907335681 : Int) * (427492014702222364355605268931374242232466405584165542462075217100739946627153220221716733719031141347 : Int) * (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) = (4721929475021517419931165556325073943735810751821390171696358057167330262023660759374982118813465090230434651619263287502307 : Int) * 4384521665213098345563649 * 1280536967516670490388900408602751674972757509984461036293830973079783373034800334306794267192686339465 := rfl
  have hBridge23 : ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH1) = N3.frac (4721929475021517419931165556325073943735810751821390171696358057167330262023660759374982118813465090230434651619263287502307) (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 + (4721929475021517419931165556325073943735810751821390171696358057167330262023660759374982118813465090230434651619263287502307 : Int) * 1) * (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) = (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092 : Int) * 1 * 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH1)) = N3.frac (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092) (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092 : Int) * 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 = (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092 : Int) * 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P02LogY ^ 2) * q11EdgeS001G039082P02LogH1)) = q11EdgeS001G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 0 5 q11EdgeS001G039082P02LogH1 q11EdgeS001G039082P02LogH0 q11EdgeS001G039082P02LogH1_exact hBridge32
theorem q11EdgeS001G039082P02LogP0_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P02LogP0 := by
  have hBridge1 : q11EdgeS001G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P02LogP1_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P02LogP1 := by
  have hBridge1 : q11EdgeS001G039082P02LogP1 = N3.frac (11045655386827907335681) (4384521665213098345563649) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11045655386827907335681 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 1 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP0 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11045655386827907335681 : Int) * 4384521665213098345563649 = (11045655386827907335681 : Int) * 4384521665213098345563649 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP0 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 0 q11EdgeS001G039082P02LogP0 q11EdgeS001G039082P02LogP1 q11EdgeS001G039082P02LogP0_exact hBridge19
theorem q11EdgeS001G039082P02LogP2_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P02LogP2 := by
  have hBridge1 : q11EdgeS001G039082P02LogP2 = N3.frac (122006502924560367239632925812206412015733761) (19224030232723040850844362258793134363439510195201) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP1 = N3.frac (11045655386827907335681) (4384521665213098345563649) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19224030232723040850844362258793134363439510195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11045655386827907335681 : Int) * (11045655386827907335681 : Int) * (19224030232723040850844362258793134363439510195201 : Int) = (122006502924560367239632925812206412015733761 : Int) * 4384521665213098345563649 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP1 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (122006502924560367239632925812206412015733761) (19224030232723040850844362258793134363439510195201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19224030232723040850844362258793134363439510195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19224030232723040850844362258793134363439510195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122006502924560367239632925812206412015733761 : Int) * 19224030232723040850844362258793134363439510195201 = (122006502924560367239632925812206412015733761 : Int) * 19224030232723040850844362258793134363439510195201 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP1 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 1 q11EdgeS001G039082P02LogP1 q11EdgeS001G039082P02LogP2 q11EdgeS001G039082P02LogP1_exact hBridge19
theorem q11EdgeS001G039082P02LogP3_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P02LogP3 := by
  have hBridge1 : q11EdgeS001G039082P02LogP3 = N3.frac (1347641786256705050854618287840147591502951277451657428721751626241) (84288177048085773592865990132113269072223368940865243050691276524359848449) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP2 = N3.frac (122006502924560367239632925812206412015733761) (19224030232723040850844362258793134363439510195201) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (19224030232723040850844362258793134363439510195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84288177048085773592865990132113269072223368940865243050691276524359848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122006502924560367239632925812206412015733761 : Int) * (11045655386827907335681 : Int) * (84288177048085773592865990132113269072223368940865243050691276524359848449 : Int) = (1347641786256705050854618287840147591502951277451657428721751626241 : Int) * 19224030232723040850844362258793134363439510195201 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP2 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (1347641786256705050854618287840147591502951277451657428721751626241) (84288177048085773592865990132113269072223368940865243050691276524359848449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84288177048085773592865990132113269072223368940865243050691276524359848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84288177048085773592865990132113269072223368940865243050691276524359848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1347641786256705050854618287840147591502951277451657428721751626241 : Int) * 84288177048085773592865990132113269072223368940865243050691276524359848449 = (1347641786256705050854618287840147591502951277451657428721751626241 : Int) * 84288177048085773592865990132113269072223368940865243050691276524359848449 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP2 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 2 q11EdgeS001G039082P02LogP2 q11EdgeS001G039082P02LogP3 q11EdgeS001G039082P02LogP2_exact hBridge19
theorem q11EdgeS001G039082P02LogP4_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P02LogP4 := by
  have hBridge1 : q11EdgeS001G039082P02LogP4 = N3.frac (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121) (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP3 = N3.frac (1347641786256705050854618287840147591502951277451657428721751626241) (84288177048085773592865990132113269072223368940865243050691276524359848449) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (84288177048085773592865990132113269072223368940865243050691276524359848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1347641786256705050854618287840147591502951277451657428721751626241 : Int) * (11045655386827907335681 : Int) * (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 : Int) = (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121 : Int) * 84288177048085773592865990132113269072223368940865243050691276524359848449 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP3 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121) (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121 : Int) * 369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 = (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121 : Int) * 369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP3 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 3 q11EdgeS001G039082P02LogP3 q11EdgeS001G039082P02LogP4 q11EdgeS001G039082P02LogP3_exact hBridge19
theorem q11EdgeS001G039082P02LogP5_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P02LogP5 := by
  have hBridge1 : q11EdgeS001G039082P02LogP5 = N3.frac (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401) (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP4 = N3.frac (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121) (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14885586755880757444297890755030527189879496165186497778750684058833717138398615235205121 : Int) * (11045655386827907335681 : Int) * (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 : Int) = (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401 : Int) * 369563338388649492175728833651587784984922802304317759392159010989836471294314670795611621123430401 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP4 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401) (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401 : Int) * 1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 = (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401 : Int) * 1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP4 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 4 q11EdgeS001G039082P02LogP4 q11EdgeS001G039082P02LogP5 q11EdgeS001G039082P02LogP4_exact hBridge19
theorem q11EdgeS001G039082P02LogP6_exact : (q11EdgeS001G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P02LogP6 := by
  have hBridge1 : q11EdgeS001G039082P02LogP6 = N3.frac (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081) (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601) := rfl
  have hBridge2 : q11EdgeS001G039082P02LogP5 = N3.frac (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401) (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249) := rfl
  have hBridge3 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hInt4 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge8 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge10 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge9.trans hBridge8
  have hInt11 : (1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164421061536188442109478210060987422749997226721552546541904739768121892044058393595946286666750232880637222401 : Int) * (11045655386827907335681 : Int) * (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 : Int) = (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081 : Int) * 1620358463833513224527331237997729866151046770017179841641957468286514795179475263669570741205786071907583418810386767093249 * 4384521665213098345563649 := rfl
  have hBridge15 : (q11EdgeS001G039082P02LogP5 * (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081) (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081 : Int) * 7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 = (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081 : Int) * 7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 := rfl
  have hBridge19 : (q11EdgeS001G039082P02LogP5 * (q11EdgeS001G039082P02LogY ^ 2)) = q11EdgeS001G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02LogY ^ 2) 5 q11EdgeS001G039082P02LogP5 q11EdgeS001G039082P02LogP6 q11EdgeS001G039082P02LogP5_exact hBridge19
def q11EdgeS001G039082P02LogPositive : QI := ⟨((1413780534475 : Rat) / 1099511627776), ((1413780534477 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P02LogPositive_exact : logPos q11EdgeS001G039082P02LogArgument q11EdgeS001G039082P02LogK = q11EdgeS001G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P02LogArgument q11EdgeS001G039082P02LogK q11EdgeS001G039082P02LogDown q11EdgeS001G039082P02LogUp q11EdgeS001G039082P02LogY q11EdgeS001G039082P02LogH0 q11EdgeS001G039082P02LogP6 q11EdgeS001G039082P02LogPositive
    q11EdgeS001G039082P02LogDown_exact q11EdgeS001G039082P02LogUp_exact q11EdgeS001G039082P02LogY_exact q11EdgeS001G039082P02LogH0_exact q11EdgeS001G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02LogDown = N3.frac (994413314817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P02LogUp = N3.frac (497206657409) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P02LogY = N3.frac (-105098312959) (2093924942593) := rfl
  have hBridge7 : q11EdgeS001G039082P02LogH0 = N3.frac (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092) (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785) := rfl
  have hBridge8 : q11EdgeS001G039082P02LogP6 = N3.frac (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081) (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (994413314817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994413314816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093924942593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093924942592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105098312959 : Int) * 1 < (0 : Int) * 2093924942593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105098312958 rfl
  have hBridge16 : q11EdgeS001G039082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P02LogY) = N3.frac (105098312959) (2093924942593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105098312959) (2093924942593))
  have hInt18 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105098312959 : Int) * (5619264006658144840407133905218459060157112868861349541461078985669941095558905449374437600396862204250006980829609411265610092 : Int) * (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) = (-590575167171001966163460068146869453568121256001476440087567625353757745540145169937845173701126406543865813549165003358924829723084782228 : Int) * 2093924942593 * 5614542077183123322987202739662133986213377058109528151289382627612773765296881788615062618278048739159776546177990147978107785 := rfl
  have hBridge22 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0) = N3.frac (-590575167171001966163460068146869453568121256001476440087567625353757745540145169937845173701126406543865813549165003358924829723084782228) (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-590575167171001966163460068146869453568121256001476440087567625353757745540145169937845173701126406543865813549165003358924829723084782228 : Int) * (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) = (-1181150334342003932326920136293738907136242512002952880175135250707515491080290339875690347402252813087731627098330006717849659446169564456 : Int) * 1 * 11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) = N3.frac (-1181150334342003932326920136293738907136242512002952880175135250707515491080290339875690347402252813087731627098330006717849659446169564456) (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14876283033340211469087854927181419996707341350659225979754486776303208569880070987972161940629414382528285961966022685145878831906163494058880266852947889563393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105098312959 : Int) * (1816138384065162702483774714680589326785482744510981018117785230786033071081295585901017104795694419971019470360580146277528159790081 : Int) * (14876283033340211469087854927181419996707341350659225979754486776303208569880070987972161940629414382528285961966022685145878831906163494058880266852947889563393 : Int) = (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 2093924942593 * 7104496790089453393867070649096001408532537798768639465914859699405451166421340830603806250511417460337513572626366440492232091046112513458247705601 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) = N3.frac (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679) (14876283033340211469087854927181419996707341350659225979754486776303208569880070987972161940629414382528285961966022685145878831906163494058880266852947889563393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093924942593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105098312959 : Int) * (-105098312959 : Int) * (4384521665213098345563649 : Int) = (11045655386827907335681 : Int) * 2093924942593 * 2093924942593 := rfl
  have hBridge37 : (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) = N3.frac (11045655386827907335681) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P02LogY ^ 2) = (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogY) := pow_two q11EdgeS001G039082P02LogY
  have hBridge39 : (q11EdgeS001G039082P02LogY ^ 2) = N3.frac (11045655386827907335681) (4384521665213098345563649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4384521665213098345563649 - (11045655386827907335681 : Int) * 1) * (4384521665213098345563649 : Int) = (4373476009826270438227968 : Int) * 1 * 4384521665213098345563649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2)) = N3.frac (4373476009826270438227968) (4384521665213098345563649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14876283033340211469087854927181419996707341350659225979754486776303208569880070987972161940629414382528285961966022685145878831906163494058880266852947889563393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4384521665213098345563649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14838806129730201677500079304822625375931947259111727947713811906077218013368016625474285903962792437031004079660281878518313647532463390232659831052018936446976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4373476009826270438227968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 4384521665213098345563649 * (14838806129730201677500079304822625375931947259111727947713811906077218013368016625474285903962792437031004079660281878518313647532463390232659831052018936446976 : Int) = (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 14876283033340211469087854927181419996707341350659225979754486776303208569880070987972161940629414382528285961966022685145878831906163494058880266852947889563393 * (4373476009826270438227968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))) = N3.frac (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679) (14838806129730201677500079304822625375931947259111727947713811906077218013368016625474285903962792437031004079660281878518313647532463390232659831052018936446976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14838806129730201677500079304822625375931947259111727947713811906077218013368016625474285903962792437031004079660281878518313647532463390232659831052018936446976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * (7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 : Int) = (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 1 * 14838806129730201677500079304822625375931947259111727947713811906077218013368016625474285903962792437031004079660281878518313647532463390232659831052018936446976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2)))) = N3.frac (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679) (7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G039082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G039082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497206657409 : Int) * 1099511627776 - (994413314817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994413314817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (994413314817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (994413314817 : Int) = (1 : Int) * 1099511627776 * (994413314817 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) / q11EdgeS001G039082P02LogDown) = N3.frac (1) (994413314817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1181150334342003932326920136293738907136242512002952880175135250707515491080290339875690347402252813087731627098330006717849659446169564456 : Int) * 7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 - (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505) * (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) = (-286985147291279662563098306115454988852029998054360020222719127866726864816505301877427443660051928549499373932902966060471849343129202734368075451570612276582271 : Int) * 11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 * 7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) = N3.frac (-286985147291279662563098306115454988852029998054360020222719127866726864816505301877427443660051928549499373932902966060471849343129202734368075451570612276582271) (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-286985147291279662563098306115454988852029998054360020222719127866726864816505301877427443660051928549499373932902966060471849343129202734368075451570612276582271 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880) * (272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000 : Int) = (350277267066240103206646587243172804004311156580637717090357695113640545717936288901789618731304791264305187048403622237011776157479476461063217310257703589911041540033790154417 : Int) * 2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogK : Rat) * L2.lo)) = N3.frac (350277267066240103206646587243172804004311156580637717090357695113640545717936288901789618731304791264305187048403622237011776157479476461063217310257703589911041540033790154417) (272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1181150334342003932326920136293738907136242512002952880175135250707515491080290339875690347402252813087731627098330006717849659446169564456 : Int) * 7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 + (190873080265333008354893961583151508789055786940509322454251441309098545270625896018210363676229991905844184006238676790277653406553292681959679 : Int) * 11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505) * (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) = (-286985147291279515590826501809038555583679579027698252649763183674548575042895493871547585278111994527519343235809198560450164539348074220574952405535247167629441 : Int) * 11756429696651654479234417893920686231297719809850656959294937937454488803132769654827702153952963478657191135510455834165178918726891386505 * 7419403064865100838750039652411312687965973629555863973856905953038609006684008312737142951981396218515502039830140939259156823766231695116329915526009468223488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) = N3.frac (-286985147291279515590826501809038555583679579027698252649763183674548575042895493871547585278111994527519343235809198560450164539348074220574952405535247167629441) (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994413314817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-286985147291279515590826501809038555583679579027698252649763183674548575042895493871547585278111994527519343235809198560450164539348074220574952405535247167629441 : Int) * 994413314817 + (1 : Int) * 2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880) * (952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960 : Int) = (-95661715762802332518971829009434588423535522237913261494735427370569720585788314174823233791116823031239001506206218211995013432309305348562933471625788603316267 : Int) * 2856470179973063822918765266178355384866899847379007629934908791919864467573343200403800036512837544128468285334604261614775377149999202619787017477513645266042880 * 994413314817 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) / q11EdgeS001G039082P02LogDown)) = N3.frac (-95661715762802332518971829009434588423535522237913261494735427370569720585788314174823233791116823031239001506206218211995013432309305348562933471625788603316267) (952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-95661715762802332518971829009434588423535522237913261494735427370569720585788314174823233791116823031239001506206218211995013432309305348562933471625788603316267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960) * (90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000 : Int) = (116759089022171353963598323761560726564518824103672176833649818120466334247154165829074445843054920002752645099384903984728252016001462628309474542433454604683515134613664714181 : Int) * 952156726657687940972921755392785128288966615793002543311636263973288155857781066801266678837612514709489428444868087204925125716666400873262339159171215088680960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) / q11EdgeS001G039082P02LogDown)) + ((q11EdgeS001G039082P02LogK : Rat) * L2.hi)) = N3.frac (116759089022171353963598323761560726564518824103672176833649818120466334247154165829074445843054920002752645099384903984728252016001462628309474542433454604683515134613664714181) (90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413780534475 : Int) * 272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000 ≤ (350277267066240103206646587243172804004311156580637717090357695113640545717936288901789618731304791264305187048403622237011776157479476461063217310257703589911041540033790154417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154634883762868146207137894082293117529217630878792177328815545088159450340305572301373585181081609303744058748797692060444827665606531980515146440518185918106482725838066286592 rfl
  have hInt115 : (350277267066240103206646587243172804004311156580637717090357695113640545717936288901789618731304791264305187048403622237011776157479476461063217310257703589911041540033790154417 : Int) * 1099511627776 < ((1413780534475 : Int)+1) * 272414224622064955036045576684794939505281433809185755723467711631761976964315719643001559878619913494917706044636179124333894457817001592615796802283634688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117779340859196808828907682602501821976063802930393578394652166543602526624010147341627974697538304191173647295838487063889066792210469612100650361765448769893517274161933713407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogK : Rat) * L2.lo))) = N3.frac (1413780534475) 1099511627776 := root129_rdn_cert (1413780534475 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413780534477 : Int)-1) * 90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000 < (116759089022171353963598323761560726564518824103672176833649818120466334247154165829074445843054920002752645099384903984728252016001462628309474542433454604683515134613664714181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61147139297387992323682511148379071238601221084243290506583398221279667514641457016812054758143360107127331487613364443890190646680140549850874371716484476602250781845100691455 rfl
  have hInt119 : (116759089022171353963598323761560726564518824103672176833649818120466334247154165829074445843054920002752645099384903984728252016001462628309474542433454604683515134613664714181 : Int) * 1099511627776 ≤ (1413780534477 : Int) * 90804741540688318345348525561598313168427144603061918574489237210587325654771906547667186626206637831639235348212059708111298152605667197538598934094544896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29657602243300326021666014413219241929825923518818628067905838989307658140130449530855131868063277724511903860598695264221107505925526647687724562378060419397749218154899308544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) / q11EdgeS001G039082P02LogDown)) + ((q11EdgeS001G039082P02LogK : Rat) * L2.hi))) = N3.frac (1413780534477) 1099511627776 := root129_rup_cert (1413780534477 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P02LogPositive.lo = N3.frac (1413780534475) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082P02LogPositive.hi = N3.frac (1413780534477) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413780534475 : Int) * 1099511627776 = (1413780534475 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogK : Rat) * L2.lo))) = q11EdgeS001G039082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413780534477 : Int) * 1099511627776 = (1413780534477 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P02LogY * q11EdgeS001G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P02LogY) * q11EdgeS001G039082P02LogP6) / ((1 : Rat) - (q11EdgeS001G039082P02LogY ^ 2))))) + ((q11EdgeS001G039082P02LogUp - q11EdgeS001G039082P02LogDown) / q11EdgeS001G039082P02LogDown)) + ((q11EdgeS001G039082P02LogK : Rat) * L2.hi))) = q11EdgeS001G039082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P02LogValue : QI := ⟨((1413780534475 : Rat) / 1099511627776), ((1413780534477 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P02LogValue_exact : logI q11EdgeS001G039082P02LogArgument = q11EdgeS001G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P02LogArgument q11EdgeS001G039082P02LogK q11EdgeS001G039082P02LogPositive q11EdgeS001G039082P02LogValue q11EdgeS001G039082P02LogK_exact q11EdgeS001G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02LogArgument = N3.frac (91116820392875093609401774846125745355949721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (91116820392875093609401774846125745355949721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91116820392875093609401774846125745355949720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P02LogPositive.lo = N3.frac (1413780534475) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P02LogPositive.hi = N3.frac (1413780534477) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082P02LogValue.lo = N3.frac (1413780534475) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P02LogValue.hi = N3.frac (1413780534477) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413780534475 : Int) * 1099511627776 = (1413780534475 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P02LogPositive.lo = q11EdgeS001G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1413780534477 : Int) * 1099511627776 = (1413780534477 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082P02LogPositive.hi = q11EdgeS001G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P02AtanMagnitude : Rat := ((9519882626498019013189 : Rat) / 699038747550000000000)
def q11EdgeS001G039082P02AtanReduced : Rat := ((699038747550000000000 : Rat) / 9519882626498019013189)
def q11EdgeS001G039082P02AtanRatio : Rat := ((699038747550000000000 : Rat) / 9519882626498019013189)
def q11EdgeS001G039082P02AtanDown : Rat := ((10092052357 : Rat) / 137438953472)
def q11EdgeS001G039082P02AtanUp : Rat := ((80736418857 : Rat) / 1099511627776)
def q11EdgeS001G039082P02AtanIndex : Nat := 0
theorem q11EdgeS001G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P02AtanArgument = q11EdgeS001G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P02AtanArgument = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (9519882626498019013189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519882626498019013189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P02AtanMagnitude = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9519882626498019013189 : Int) * 699038747550000000000 = (9519882626498019013189 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P02AtanArgument = q11EdgeS001G039082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P02AtanMagnitude = q11EdgeS001G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P02AtanMagnitude = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (9519882626498019013189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8820843878948019013188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (9519882626498019013189 : Int) = (699038747550000000000 : Int) * 1 * (9519882626498019013189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P02AtanMagnitude) = N3.frac (699038747550000000000) (9519882626498019013189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P02AtanReduced = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hInt14 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 9519882626498019013189 = (699038747550000000000 : Int) * 9519882626498019013189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P02AtanMagnitude) = q11EdgeS001G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P02AtanIndex_exact : atIdx q11EdgeS001G039082P02AtanReduced = q11EdgeS001G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P02AtanReduced = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9519882626498019013189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9519882626498019013188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (699038747550000000000 : Int) * 8 < (1 : Int) * 9519882626498019013189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3927572646098019013188 rfl
  have hBridge13 : q11EdgeS001G039082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P02AtanIndex]
theorem q11EdgeS001G039082P02AtanRatio_exact : (q11EdgeS001G039082P02AtanReduced - (q11EdgeS001G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P02AtanReduced * ((q11EdgeS001G039082P02AtanIndex : Rat) / 4)) = q11EdgeS001G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P02AtanReduced = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 1 - (0 : Int) * 9519882626498019013189) * (9519882626498019013189 : Int) = (699038747550000000000 : Int) * 9519882626498019013189 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P02AtanReduced - ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (699038747550000000000) (9519882626498019013189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9519882626498019013189 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P02AtanReduced * ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P02AtanReduced * ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (699038747550000000000 : Int) * 1 * (9519882626498019013189 : Int) = (699038747550000000000 : Int) * 9519882626498019013189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P02AtanReduced - ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P02AtanReduced * ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (699038747550000000000) (9519882626498019013189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P02AtanRatio = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hInt35 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9519882626498019013189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (699038747550000000000 : Int) * 9519882626498019013189 = (699038747550000000000 : Int) * 9519882626498019013189 := rfl
  have hBridge38 : ((q11EdgeS001G039082P02AtanReduced - ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P02AtanReduced * ((q11EdgeS001G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P02AtanDown_exact : rdn q11EdgeS001G039082P02AtanRatio = q11EdgeS001G039082P02AtanDown := by
  have hBridge1 : q11EdgeS001G039082P02AtanRatio = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hInt2 : 0 < (9519882626498019013189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80736418856 : Int) * 9519882626498019013189 ≤ (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4295364445721107708216 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 < ((80736418856 : Int)+1) * 9519882626498019013189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5224518180776911304972 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P02AtanRatio) = N3.frac (80736418856) 1099511627776 := root129_rdn_cert (80736418856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80736418856 : Int) * 137438953472 = (10092052357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P02AtanRatio) = q11EdgeS001G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P02AtanUp_exact : rup q11EdgeS001G039082P02AtanRatio = q11EdgeS001G039082P02AtanUp := by
  have hBridge1 : q11EdgeS001G039082P02AtanRatio = N3.frac (699038747550000000000) (9519882626498019013189) := rfl
  have hInt2 : 0 < (9519882626498019013189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80736418857 : Int)-1) * 9519882626498019013189 < (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295364445721107708215 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 ≤ (80736418857 : Int) * 9519882626498019013189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5224518180776911304973 rfl
  have hBridge5 : (rup q11EdgeS001G039082P02AtanRatio) = N3.frac (80736418857) 1099511627776 := root129_rup_cert (80736418857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P02AtanUp = N3.frac (80736418857) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80736418857 : Int) * 1099511627776 = (80736418857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P02AtanRatio) = q11EdgeS001G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P02AtanH0 : Rat := ((8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G039082P02AtanH1 : Rat := ((146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G039082P02AtanH2 : Rat := ((4652897010634399176925833515272056730308976914963336236583980525570797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G039082P02AtanH3 : Rat := ((35176894918871126434160413853297927493284762575 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G039082P02AtanH4 : Rat := ((206867479559276526103583 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P02AtanP1 : Rat := ((101849520776429255449 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G039082P02AtanP2 : Rat := ((10373324882388294565718457677088496191601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G039082P02AtanP3 : Rat := ((1056518168129457170100362412125453228614829045647836477283849 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G039082P02AtanP4 : Rat := ((107605869115576125284376095126578523368501943056375131762619834317681880902943201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G039082P02AtanP5 : Rat := ((10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G039082P02AtanP6 : Rat := ((1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G039082P02AtanH6_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 6 0 = q11EdgeS001G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P02AtanH5_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 5 1 = q11EdgeS001G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-101849520776429255449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH6)) = q11EdgeS001G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 5 0 q11EdgeS001G039082P02AtanH6 q11EdgeS001G039082P02AtanH5 q11EdgeS001G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23e957463914262e : q11EdgeS001G039082P02AtanH4 = N3.frac (206867479559276526103583) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanH4_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 4 2 = q11EdgeS001G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH4 = N3.frac (206867479559276526103583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_23e957463914262e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-101849520776429255449 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-101849520776429255449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH5) = N3.frac (-101849520776429255449) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-101849520776429255449 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206867479559276526103583 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH5)) = N3.frac (206867479559276526103583) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206867479559276526103583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206867479559276526103583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH5)) = q11EdgeS001G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 4 1 q11EdgeS001G039082P02AtanH5 q11EdgeS001G039082P02AtanH4 q11EdgeS001G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81f5976ea53f83bc : q11EdgeS001G039082P02AtanH3 = N3.frac (35176894918871126434160413853297927493284762575) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanH3_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 3 3 = q11EdgeS001G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH3 = N3.frac (35176894918871126434160413853297927493284762575) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_81f5976ea53f83bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH4 = N3.frac (206867479559276526103583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_23e957463914262e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-101849520776429255449 : Int) * (206867479559276526103583 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-21069353657340088861737698653868161741173767 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH4) = N3.frac (-21069353657340088861737698653868161741173767) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-21069353657340088861737698653868161741173767 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35176894918871126434160413853297927493284762575 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH4)) = N3.frac (35176894918871126434160413853297927493284762575) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35176894918871126434160413853297927493284762575 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35176894918871126434160413853297927493284762575 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH4)) = q11EdgeS001G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 3 2 q11EdgeS001G039082P02AtanH4 q11EdgeS001G039082P02AtanH3 q11EdgeS001G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdf1552b97e6e47e : q11EdgeS001G039082P02AtanH2 = N3.frac (4652897010634399176925833515272056730308976914963336236583980525570797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanH2_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 2 4 = q11EdgeS001G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH2 = N3.frac (4652897010634399176925833515272056730308976914963336236583980525570797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bdf1552b97e6e47e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH3 = N3.frac (35176894918871126434160413853297927493284762575) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_81f5976ea53f83bc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-101849520776429255449 : Int) * (35176894918871126434160413853297927493284762575 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3582749889889833500045369710818856779731671248363589153443990021175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH3) = N3.frac (-3582749889889833500045369710818856779731671248363589153443990021175) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3582749889889833500045369710818856779731671248363589153443990021175 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4652897010634399176925833515272056730308976914963336236583980525570797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH3)) = N3.frac (4652897010634399176925833515272056730308976914963336236583980525570797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4652897010634399176925833515272056730308976914963336236583980525570797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4652897010634399176925833515272056730308976914963336236583980525570797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH3)) = q11EdgeS001G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 2 3 q11EdgeS001G039082P02AtanH3 q11EdgeS001G039082P02AtanH2 q11EdgeS001G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecd79102ca0daf72 : q11EdgeS001G039082P02AtanH1 = N3.frac (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanH1_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 1 5 = q11EdgeS001G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH1 = N3.frac (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecd79102ca0daf72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH2 = N3.frac (4652897010634399176925833515272056730308976914963336236583980525570797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bdf1552b97e6e47e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-101849520776429255449 : Int) * (4652897010634399176925833515272056730308976914963336236583980525570797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-473895330755193813306035607218354984351152128268784951100596997522675115097089620447522853 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH2) = N3.frac (-473895330755193813306035607218354984351152128268784951100596997522675115097089620447522853) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-473895330755193813306035607218354984351152128268784951100596997522675115097089620447522853 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH2)) = N3.frac (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH2)) = q11EdgeS001G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 1 4 q11EdgeS001G039082P02AtanH2 q11EdgeS001G039082P02AtanH1 q11EdgeS001G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_95b1f0cb25401c2f : q11EdgeS001G039082P02AtanH0 = N3.frac (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanH0_exact : hsum (-q11EdgeS001G039082P02AtanDown ^ 2) 0 6 = q11EdgeS001G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge8 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (-101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P02AtanH0 = N3.frac (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_95b1f0cb25401c2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P02AtanH1 = N3.frac (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecd79102ca0daf72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-101849520776429255449 : Int) * (146574639210890520539197387524833631016551722539490988141695791690246724961568778857166475227 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-14928556761607216279684922859159363014845402123596785113292827791973769273222664470610084169035740518343313261923 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH1) = N3.frac (-14928556761607216279684922859159363014845402123596785113292827791973769273222664470610084169035740518343313261923) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-14928556761607216279684922859159363014845402123596785113292827791973769273222664470610084169035740518343313261923 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH1)) = N3.frac (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P02AtanDown ^ 2)) * q11EdgeS001G039082P02AtanH1)) = q11EdgeS001G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P02AtanDown ^ 2) 0 5 q11EdgeS001G039082P02AtanH1 q11EdgeS001G039082P02AtanH0 q11EdgeS001G039082P02AtanH1_exact hBridge33
theorem q11EdgeS001G039082P02AtanP0_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a5756a1bf89636c : q11EdgeS001G039082P02AtanP1 = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP1_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP1 = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7a5756a1bf89636c
  have hBridge2 : q11EdgeS001G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP0 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101849520776429255449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (101849520776429255449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP0 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 0 q11EdgeS001G039082P02AtanP0 q11EdgeS001G039082P02AtanP1 q11EdgeS001G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a74affc8d342aee : q11EdgeS001G039082P02AtanP2 = N3.frac (10373324882388294565718457677088496191601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP2_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP2 = N3.frac (10373324882388294565718457677088496191601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a74affc8d342aee
  have hBridge2 : q11EdgeS001G039082P02AtanP1 = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7a5756a1bf89636c
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101849520776429255449 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (10373324882388294565718457677088496191601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP1 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (10373324882388294565718457677088496191601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10373324882388294565718457677088496191601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (10373324882388294565718457677088496191601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP1 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 1 q11EdgeS001G039082P02AtanP1 q11EdgeS001G039082P02AtanP2 q11EdgeS001G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_596e749127b0e6dc : q11EdgeS001G039082P02AtanP3 = N3.frac (1056518168129457170100362412125453228614829045647836477283849) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP3_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP3 = N3.frac (1056518168129457170100362412125453228614829045647836477283849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_596e749127b0e6dc
  have hBridge2 : q11EdgeS001G039082P02AtanP2 = N3.frac (10373324882388294565718457677088496191601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a74affc8d342aee
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10373324882388294565718457677088496191601 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1056518168129457170100362412125453228614829045647836477283849 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP2 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (1056518168129457170100362412125453228614829045647836477283849) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1056518168129457170100362412125453228614829045647836477283849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1056518168129457170100362412125453228614829045647836477283849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP2 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 2 q11EdgeS001G039082P02AtanP2 q11EdgeS001G039082P02AtanP3 q11EdgeS001G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ed672a8340a03cf : q11EdgeS001G039082P02AtanP4 = N3.frac (107605869115576125284376095126578523368501943056375131762619834317681880902943201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP4_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP4 = N3.frac (107605869115576125284376095126578523368501943056375131762619834317681880902943201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6ed672a8340a03cf
  have hBridge2 : q11EdgeS001G039082P02AtanP3 = N3.frac (1056518168129457170100362412125453228614829045647836477283849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_596e749127b0e6dc
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1056518168129457170100362412125453228614829045647836477283849 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (107605869115576125284376095126578523368501943056375131762619834317681880902943201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP3 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (107605869115576125284376095126578523368501943056375131762619834317681880902943201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107605869115576125284376095126578523368501943056375131762619834317681880902943201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (107605869115576125284376095126578523368501943056375131762619834317681880902943201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP3 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 3 q11EdgeS001G039082P02AtanP3 q11EdgeS001G039082P02AtanP4 q11EdgeS001G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be3ad157ca5037f9 : q11EdgeS001G039082P02AtanP5 = N3.frac (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP5_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP5 = N3.frac (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be3ad157ca5037f9
  have hBridge2 : q11EdgeS001G039082P02AtanP4 = N3.frac (107605869115576125284376095126578523368501943056375131762619834317681880902943201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6ed672a8340a03cf
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107605869115576125284376095126578523368501943056375131762619834317681880902943201 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP4 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP4 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 4 q11EdgeS001G039082P02AtanP4 q11EdgeS001G039082P02AtanP5 q11EdgeS001G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c827bf65e39d3a4 : q11EdgeS001G039082P02AtanP6 = N3.frac (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanP6_exact : (q11EdgeS001G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P02AtanP6 = N3.frac (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4c827bf65e39d3a4
  have hBridge2 : q11EdgeS001G039082P02AtanP5 = N3.frac (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be3ad157ca5037f9
  have hBridge3 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10092052357 : Int) * (10092052357 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (101849520776429255449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P02AtanDown ^ 2) = (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanDown) := pow_two q11EdgeS001G039082P02AtanDown
  have hBridge10 : (q11EdgeS001G039082P02AtanDown ^ 2) = N3.frac (101849520776429255449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10959606202152597723022883871344836779014066329198951215730723055025616051579413334223601385166752249 : Int) * (101849520776429255449 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P02AtanP5 * (q11EdgeS001G039082P02AtanDown ^ 2)) = N3.frac (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P02AtanP5 * (q11EdgeS001G039082P02AtanDown ^ 2)) = q11EdgeS001G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P02AtanDown ^ 2) 5 q11EdgeS001G039082P02AtanP5 q11EdgeS001G039082P02AtanP6 q11EdgeS001G039082P02AtanP5_exact hBridge19
def q11EdgeS001G039082P02AtanSeries : QI := ⟨((20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Rat) / (45045 * 2 ^ 481)), ((20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G039082P02AtanShifted : QI := ⟨((20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Rat) / (45045 * 2 ^ 481)), ((20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G039082P02AtanPositive : QI := ⟨((8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G039082P02AtanValue : QI := ⟨((205814630801 : Rat) / 137438953472), ((823258523205 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3c3a7f85c53c87ed : q11EdgeS001G039082P02AtanSeries.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_008694e8db508700 : q11EdgeS001G039082P02AtanSeries.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanSeries_exact : atser q11EdgeS001G039082P02AtanRatio = q11EdgeS001G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P02AtanRatio q11EdgeS001G039082P02AtanDown q11EdgeS001G039082P02AtanUp q11EdgeS001G039082P02AtanH0 q11EdgeS001G039082P02AtanP6 q11EdgeS001G039082P02AtanSeries
    q11EdgeS001G039082P02AtanDown_exact q11EdgeS001G039082P02AtanUp_exact q11EdgeS001G039082P02AtanH0_exact q11EdgeS001G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02AtanDown = N3.frac (10092052357) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G039082P02AtanUp = N3.frac (80736418857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P02AtanH0 = N3.frac (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_95b1f0cb25401c2f
  have hBridge7 : q11EdgeS001G039082P02AtanP6 = N3.frac (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4c827bf65e39d3a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10092052357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10092052357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10092052357 : Int) * (8318076293733196889588654551444894704038456390610947447335488705759749005277426430289548153939865180831447091182237 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (83946461465875933998718249926368227353508121235506924855885252162709554424438456844697730639433815234472236836286488832382609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) = N3.frac (83946461465875933998718249926368227353508121235506924855885252162709554424438456844697730639433815234472236836286488832382609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10092052357 : Int) * (1116230639587623928394557702480083830237991055537398034103432813428771260645616218522620449338022250487957001400516254801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) = N3.frac (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat)) = N3.frac (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((83946461465875933998718249926368227353508121235506924855885252162709554424438456844697730639433815234472236836286488832382609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) - ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat))) = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((83946461465875933998718249926368227353508121235506924855885252162709554424438456844697730639433815234472236836286488832382609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (11265058057205897574583895287286634764510905502981115731720715506554972252612452499858638763558186542755430856098732370281244615957 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (20614149711061997300564480241737294805943415857517042898250920533511061632520933291520195169540896045273000845918734345528603027537037360001822959933 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) + ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat))) = N3.frac (20614149711061997300564480241737294805943415857517042898250920533511061632520933291520195169540896045273000845918734345528603027537037360001822959933) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80736418857 : Int) * 137438953472 - (10092052357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G039082P02AtanUp - q11EdgeS001G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((20614149711061997300564480241737294805943415857517042898250920533511061632520933291520195169540896045273000845918734345528603027537037360001822959933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) + ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P02AtanUp - q11EdgeS001G039082P02AtanDown)) = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P02AtanSeries.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c3a7f85c53c87ed
  have hBridge52 : q11EdgeS001G039082P02AtanSeries.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_008694e8db508700
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) - ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat))) = q11EdgeS001G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanH0) + ((q11EdgeS001G039082P02AtanDown * q11EdgeS001G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P02AtanUp - q11EdgeS001G039082P02AtanDown)) = q11EdgeS001G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9b1eef06a926db2 : q11EdgeS001G039082P02AtanShifted.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecbc074d9b2b1659 : q11EdgeS001G039082P02AtanShifted.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanShifted_exact : atanS q11EdgeS001G039082P02AtanReduced = q11EdgeS001G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P02AtanReduced q11EdgeS001G039082P02AtanRatio q11EdgeS001G039082P02AtanIndex q11EdgeS001G039082P02AtanSeries q11EdgeS001G039082P02AtanShifted
    q11EdgeS001G039082P02AtanIndex_exact q11EdgeS001G039082P02AtanRatio_exact q11EdgeS001G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02AtanSeries.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c3a7f85c53c87ed
  have hBridge5 : q11EdgeS001G039082P02AtanSeries.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_008694e8db508700
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P02AtanSeries.lo) = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P02AtanSeries.hi) = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P02AtanShifted.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9b1eef06a926db2
  have hBridge17 : q11EdgeS001G039082P02AtanShifted.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecbc074d9b2b1659
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P02AtanSeries.lo) = q11EdgeS001G039082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P02AtanSeries.hi) = q11EdgeS001G039082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c40150b80746019b : q11EdgeS001G039082P02AtanPositive.lo = N3.frac (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa314f2e240aec33 : q11EdgeS001G039082P02AtanPositive.hi = N3.frac (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P02AtanPositive_exact : atanP q11EdgeS001G039082P02AtanMagnitude = q11EdgeS001G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P02AtanMagnitude q11EdgeS001G039082P02AtanReduced q11EdgeS001G039082P02AtanShifted q11EdgeS001G039082P02AtanPositive
    q11EdgeS001G039082P02AtanReduced_exact q11EdgeS001G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02AtanMagnitude = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (9519882626498019013189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8820843878948019013188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P02AtanShifted.lo = N3.frac (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9b1eef06a926db2
  have hBridge24 : q11EdgeS001G039082P02AtanShifted.hi = N3.frac (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecbc074d9b2b1659
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (20614149711317782068813664713493500203805253078219853641158422424334340742068526234747288993417679450580824906939707375104808183669975376645267859773 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P02AtanShifted.hi) = N3.frac (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (20614149711061919233712143804867102939549074961138124837675784874379040807962472865562484565245072024906369387685993050392770263321711310976634377923 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P02AtanShifted.lo) = N3.frac (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P02AtanPositive.lo = N3.frac (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c40150b80746019b
  have hBridge46 : q11EdgeS001G039082P02AtanPositive.hi = N3.frac (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa314f2e240aec33
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P02AtanShifted.hi) = q11EdgeS001G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P02AtanShifted.lo) = q11EdgeS001G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P02AtanValue_exact : atanI q11EdgeS001G039082P02AtanArgument = q11EdgeS001G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P02AtanArgument q11EdgeS001G039082P02AtanMagnitude q11EdgeS001G039082P02AtanPositive q11EdgeS001G039082P02AtanValue
    q11EdgeS001G039082P02AtanMagnitude_exact q11EdgeS001G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02AtanArgument = N3.frac (9519882626498019013189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (9519882626498019013189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519882626498019013189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P02AtanPositive.lo = N3.frac (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c40150b80746019b
  have hBridge10 : q11EdgeS001G039082P02AtanPositive.hi = N3.frac (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa314f2e240aec33
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646517046408 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3152490154516117772733861333506321502159439630381586206599551814416727565194266636763429245486593774026417476266013762702060399712110197483338297393967892858404864 rfl
  have hInt13 : (8032874701193853687961946257322630275100588900875501529410472586849819661542620198580075260005029310962732733284389747271173927641843216544673615285191147174731639 : Int) * 1099511627776 < ((1646517046408 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2211705228517019360390835291861155008553969920717947846838662497042808795551596032545011474594544678156138832951964193242971875086227388409218502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P02AtanPositive.lo) = N3.frac (1646517046408) 1099511627776 := root129_rdn_cert (1646517046408 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646517046410 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3154127364561204391822169570381395476107688078413983377601879865515943492552983100775101670029192994747586753805371431404243623086871313099575003411404597911093247 rfl
  have hInt17 : (8032874701198733884275951394634875376359477500066062071820504736800204491807866792468320902246010810620509516338334607407606231289302278719506684561900425436225673 : Int) * 1099511627776 ≤ (1646517046410 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2210068018471932741302527054986081034605721472685550675836334445943592868192879568533339050051945457434969555412606524540788651711466272792981796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G039082P02AtanPositive.hi) = N3.frac (1646517046410) 1099511627776 := root129_rup_cert (1646517046410 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P02AtanValue.lo = N3.frac (205814630801) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G039082P02AtanValue.hi = N3.frac (823258523205) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646517046408 : Int) * 137438953472 = (205814630801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P02AtanPositive.lo) = q11EdgeS001G039082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646517046410 : Int) * 549755813888 = (823258523205 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P02AtanPositive.hi) = q11EdgeS001G039082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P02 : EV := ⟨⟨((-515424880345 : Rat) / 1099511627776), ((-257712440171 : Rat) / 549755813888)⟩, ⟨((1413780534475 : Rat) / 2199023255552), ((1413780534477 : Rat) / 2199023255552)⟩, ⟨((205814630801 : Rat) / 137438953472), ((823258523205 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G039082P02AtU_exact : edge q11EdgeS001G039082P02U q11EdgeS001G039082Y = q11EdgeS001G039082P02 := by
  refine q11Edge082_exact q11EdgeS001G039082P02U q11EdgeS001G039082Y q11EdgeS001G039082P02LogArgument q11EdgeS001G039082P02AtanArgument q11EdgeS001G039082P02LogValue q11EdgeS001G039082P02AtanValue q11EdgeS001G039082P02
    q11EdgeS001G039082P02LogArgument_exact q11EdgeS001G039082P02AtanArgument_exact q11EdgeS001G039082P02LogValue_exact q11EdgeS001G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P02U = N3.frac (9519882626498019013189) (5018636378809567805000) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (5018636378809567805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018636378809567804999 rfl
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (9519882626498019013189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519882626498019013189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P02LogValue.lo = N3.frac (1413780534475) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P02LogValue.hi = N3.frac (1413780534477) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1413780534475 : Int) * (2199023255552 : Int) = (1413780534475 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) = N3.frac (1413780534475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1413780534477 : Int) * (2199023255552 : Int) = (1413780534477 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) = N3.frac (1413780534477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P02AtanValue.lo = N3.frac (205814630801) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G039082P02AtanValue.hi = N3.frac (823258523205) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1413780534475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785242721077 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-785242721077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9519882626498019013189 : Int) * (-785242721077 : Int) * (11036098108161516100797186703360000 : Int) = (-7475418537964962113266612711284553 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7475418537964962113266612711284553) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (205814630801 : Int) * (1077743955875148056718475264 : Int) = (224800627722807333261796875 : Int) * 1003727275761913561 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.lo) = N3.frac (224800627722807333261796875) (1077743955875148056718475264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7475418537964962113266612711284553 : Int) * 1077743955875148056718475264 + (224800627722807333261796875 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (-5173460110083415020665812711284553 : Int) * 11036098108161516100797186703360000 * 1077743955875148056718475264 := rfl
  have hBridge57 : ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.lo)) = N3.frac (-5173460110083415020665812711284553) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1413780534477 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785242721075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-785242721075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9519882626498019013189 : Int) * (-785242721075 : Int) * (441443924326460644031887468134400 : Int) = (-299016741517836893920544666930327 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (-299016741517836893920544666930327) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (823258523205 : Int) * (4310975823500592226873901056 : Int) = (899202510892321581090234375 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.hi) = N3.frac (899202510892321581090234375) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-299016741517836893920544666930327 : Int) * 4310975823500592226873901056 + (899202510892321581090234375 : Int) * 441443924326460644031887468134400) * (441443924326460644031887468134400 : Int) = (-206938404402463164016904666930327 : Int) * 441443924326460644031887468134400 * 4310975823500592226873901056 := rfl
  have hBridge77 : ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.hi)) = N3.frac (-206938404402463164016904666930327) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-515424880345 : Int) * 11036098108161516100797186703360000 ≤ (-5173460110083415020665812711284553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2810503673944502193522216504655872 rfl
  have hInt80 : (-5173460110083415020665812711284553 : Int) * 1099511627776 < ((-515424880345 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8225594434217013907274970198704127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.lo))) = N3.frac (-515424880345) 1099511627776 := root129_rdn_cert (-515424880345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441443924326460644031887468134400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-515424880342 : Int)-1) * 441443924326460644031887468134400 < (-206938404402463164016904666930327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189886226728194222039388492136447 rfl
  have hInt84 : (-206938404402463164016904666930327 : Int) * 1099511627776 ≤ (-515424880342 : Int) * 441443924326460644031887468134400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251557697598266421992498975997952 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.hi))) = N3.frac (-515424880342) 1099511627776 := root129_rup_cert (-515424880342 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P02.g.lo = N3.frac (-515424880345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-515424880345 : Int) * 1099511627776 = (-515424880345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.lo))) = q11EdgeS001G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P02.g.hi = N3.frac (-257712440171) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-515424880342 : Int) * 549755813888 = (-257712440171 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P02AtanValue.hi))) = q11EdgeS001G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P02.l.lo = N3.frac (1413780534475) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1413780534475 : Int) * 2199023255552 = (1413780534475 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.lo) = q11EdgeS001G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P02.l.hi = N3.frac (1413780534477) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1413780534477 : Int) * 2199023255552 = (1413780534477 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P02LogValue.hi) = q11EdgeS001G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P02.a.lo = N3.frac (205814630801) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205814630801 : Int) * 137438953472 = (205814630801 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G039082P02AtanValue.lo = q11EdgeS001G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P02.a.hi = N3.frac (823258523205) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823258523205 : Int) * 549755813888 = (823258523205 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G039082P02AtanValue.hi = q11EdgeS001G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P02_exact : edge (q11EdgeS001G039082X - pinnedEdge 2) q11EdgeS001G039082Y = q11EdgeS001G039082P02 := by
  rw [q11EdgeS001G039082P02U_exact]
  exact q11EdgeS001G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
