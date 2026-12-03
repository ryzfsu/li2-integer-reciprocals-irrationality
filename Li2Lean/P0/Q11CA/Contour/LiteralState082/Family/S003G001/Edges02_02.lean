/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082P02U : Rat := ((9503603237475058099661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082P02LogArgument : Rat := ((91463625697722965227250876603367520608314921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082P02AtanArgument : Rat := ((9503603237475058099661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082P02U_exact : q11EdgeS003G001082X - pinnedEdge 2 = q11EdgeS003G001082P02U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (16 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (9503603237475058099661 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 2) = N3.frac (9503603237475058099661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P02U = N3.frac (9503603237475058099661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9503603237475058099661 : Int) * 5043673888841805445000 = (9503603237475058099661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 2) = q11EdgeS003G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P02LogArgument_exact : q11EdgeS003G001082P02U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P02LogArgument := by
  have hBridge1 : q11EdgeS003G001082P02U = N3.frac (9503603237475058099661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9503603237475058099661 : Int) * (9503603237475058099661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (90318474495346405556628376603367520608314921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082P02U * q11EdgeS003G001082P02U) = N3.frac (90318474495346405556628376603367520608314921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02U ^ 2) = (q11EdgeS003G001082P02U * q11EdgeS003G001082P02U) := pow_two q11EdgeS003G001082P02U
  have hBridge8 : (q11EdgeS003G001082P02U ^ 2) = N3.frac (90318474495346405556628376603367520608314921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90318474495346405556628376603367520608314921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P02U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P02LogArgument = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 = (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P02U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P02AtanArgument_exact : q11EdgeS003G001082P02U / q11EdgeS003G001082Y = q11EdgeS003G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P02U = N3.frac (9503603237475058099661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9503603237475058099661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (9503603237475058099661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P02U / q11EdgeS003G001082Y) = N3.frac (9503603237475058099661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P02AtanArgument = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9503603237475058099661 : Int) * 1070117377850000000000 = (9503603237475058099661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P02U / q11EdgeS003G001082Y) = q11EdgeS003G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P02LogK : Int := 2
def q11EdgeS003G001082P02LogDown : Rat := ((494156208231 : Rat) / 549755813888)
def q11EdgeS003G001082P02LogUp : Rat := ((988312416463 : Rat) / 1099511627776)
def q11EdgeS003G001082P02LogY : Rat := ((-55599605657 : Rat) / 1043912022119)
theorem q11EdgeS003G001082P02LogK_exact : logRed q11EdgeS003G001082P02LogArgument = q11EdgeS003G001082P02LogK := by
  have hBridge1 : q11EdgeS003G001082P02LogArgument = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11206041265830856649718019765518156024436519 : Int) * 91463625697722965227250876603367520608314921 + (40290868937184105331177364926948250646184605 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P02LogArgument.num = (91463625697722965227250876603367520608314921 : Int) ∧ q11EdgeS003G001082P02LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-11206041265830856649718019765518156024436519) (40290868937184105331177364926948250646184605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91463625697722965227250876603367520608314921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91463625697722965227250876603367520608314921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91463625697722965227250876603367520608314921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91463625697722965227250876603367520608314921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P02LogArgument / pow2z (2 : Int)) = N3.frac (91463625697722965227250876603367520608314921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101754585187938483312616306908926592100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101754585187938483312616306908926592099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91463625697722965227250876603367520608314921 : Int) * 3 ≤ (4 : Int) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132627463658585037568712597825603806575055237 rfl
  have hBridge42 : (q11EdgeS003G001082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101754585187938483312616306908926592100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101754585187938483312616306908926592099999999 rfl
  have hInt45 : (2 : Int) * 101754585187938483312616306908926592100000000 ≤ (91463625697722965227250876603367520608314921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70881706717291929056520015992249377624944763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91463625697722965227250876603367520608314921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G001082P02LogDown_exact : rdn (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK) = q11EdgeS003G001082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogArgument = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91463625697722965227250876603367520608314921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK) = N3.frac (91463625697722965227250876603367520608314921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988312416462 : Int) * 101754585187938483312616306908926592100000000 ≤ (91463625697722965227250876603367520608314921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18246374816972235104070510295965358938845696 rfl
  have hInt18 : (91463625697722965227250876603367520608314921 : Int) * 1099511627776 < ((988312416462 : Int)+1) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83508210370966248208545796612961233161154303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK)) = N3.frac (988312416462) 1099511627776 := root129_rdn_cert (988312416462 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P02LogDown = N3.frac (494156208231) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988312416462 : Int) * 549755813888 = (494156208231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK)) = q11EdgeS003G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P02LogUp_exact : rup (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK) = q11EdgeS003G001082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogArgument = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91463625697722965227250876603367520608314921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (91463625697722965227250876603367520608314921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK) = N3.frac (91463625697722965227250876603367520608314921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988312416463 : Int)-1) * 101754585187938483312616306908926592100000000 < (91463625697722965227250876603367520608314921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18246374816972235104070510295965358938845695 rfl
  have hInt18 : (91463625697722965227250876603367520608314921 : Int) * 1099511627776 ≤ (988312416463 : Int) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83508210370966248208545796612961233161154304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK)) = N3.frac (988312416463) 1099511627776 := root129_rup_cert (988312416463 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P02LogUp = N3.frac (988312416463) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988312416463 : Int) * 1099511627776 = (988312416463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P02LogArgument / pow2z q11EdgeS003G001082P02LogK)) = q11EdgeS003G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P02LogY_exact : logCoordinate q11EdgeS003G001082P02LogDown = q11EdgeS003G001082P02LogY := by
  have hBridge1 : q11EdgeS003G001082P02LogDown = N3.frac (494156208231) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((494156208231 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-55599605657 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P02LogDown - (1 : Rat)) = N3.frac (-55599605657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((494156208231 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1043912022119 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P02LogDown + (1 : Rat)) = N3.frac (1043912022119) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55599605657 : Int) * 549755813888 * (1043912022119 : Int) = (-55599605657 : Int) * 549755813888 * (1043912022119 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P02LogDown - (1 : Rat)) / (q11EdgeS003G001082P02LogDown + (1 : Rat))) = N3.frac (-55599605657) (1043912022119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P02LogDown = ((q11EdgeS003G001082P02LogDown - (1 : Rat)) / (q11EdgeS003G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P02LogDown = N3.frac (-55599605657) (1043912022119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt23 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55599605657 : Int) * 1043912022119 = (-55599605657 : Int) * 1043912022119 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P02LogDown = q11EdgeS003G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P02LogH0 : Rat := ((5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468 : Rat) / 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465)
def q11EdgeS003G001082P02LogH1 : Rat := ((1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547 : Rat) / 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065)
def q11EdgeS003G001082P02LogH2 : Rat := ((898664651596174153689510206568703606905154016551591191783139759826709575008 : Rat) / 4484217133466200103452005481980244414355857333494536472271494086462434168665)
def q11EdgeS003G001082P02LogH3 : Rat := ((117828446850850498612028619974575203433696196468495 : Rat) / 822979147211268111212087847765275310938016874463253)
def q11EdgeS003G001082P02LogH4 : Rat := ((12015097254513300155366612 : Rat) / 107885478682533374979765939)
def q11EdgeS003G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P02LogP1 : Rat := ((3091316149213906401649 : Rat) / 1089752309924579545250161)
def q11EdgeS003G001082P02LogP2 : Rat := ((9556235534390694828629823808068423309919201 : Rat) / 1187560096985956870435913200238492512176070525921)
def q11EdgeS003G001082P02LogP3 : Rat := ((29541345233153739755545984001407671790750044779882679614843162449 : Rat) / 1294146358864704214560463342562841100824201250647773873671426864779923281)
def q11EdgeS003G001082P02LogP4 : Rat := ((91321637588751408764757368062763412868331399873986623980408088441615115029957148478401 : Rat) / 1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241)
def q11EdgeS003G001082P02LogP5 : Rat := ((282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249 : Rat) / 1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801)
def q11EdgeS003G001082P02LogP6 : Rat := ((872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601 : Rat) / 1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961)
theorem q11EdgeS003G001082P02LogH6_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 6 0 = q11EdgeS003G001082P02LogH6 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P02LogH5_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 5 1 = q11EdgeS003G001082P02LogH5 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1089752309924579545250161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH6)) = q11EdgeS003G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 5 0 q11EdgeS003G001082P02LogH6 q11EdgeS003G001082P02LogH5 q11EdgeS003G001082P02LogH6_exact hBridge32
theorem q11EdgeS003G001082P02LogH4_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 4 2 = q11EdgeS003G001082P02LogH4 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH4 = N3.frac (12015097254513300155366612) (107885478682533374979765939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11987275409170374997751771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (1 : Int) * (11987275409170374997751771 : Int) = (3091316149213906401649 : Int) * 1089752309924579545250161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH5) = N3.frac (3091316149213906401649) (11987275409170374997751771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11987275409170374997751771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107885478682533374979765939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11987275409170374997751771 + (3091316149213906401649 : Int) * 9) * (107885478682533374979765939 : Int) = (12015097254513300155366612 : Int) * 9 * 11987275409170374997751771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH5)) = N3.frac (12015097254513300155366612) (107885478682533374979765939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107885478682533374979765939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107885478682533374979765939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12015097254513300155366612 : Int) * 107885478682533374979765939 = (12015097254513300155366612 : Int) * 107885478682533374979765939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH5)) = q11EdgeS003G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 4 1 q11EdgeS003G001082P02LogH5 q11EdgeS003G001082P02LogH4 q11EdgeS003G001082P02LogH5_exact hBridge32
theorem q11EdgeS003G001082P02LogH3_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 3 3 = q11EdgeS003G001082P02LogH3 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH3 = N3.frac (117828446850850498612028619974575203433696196468495) (822979147211268111212087847765275310938016874463253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH4 = N3.frac (12015097254513300155366612) (107885478682533374979765939) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107885478682533374979765939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117568449601609730173155406823610758705430982066179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (12015097254513300155366612 : Int) * (117568449601609730173155406823610758705430982066179 : Int) = (37142464177252634124744735852063532609316343188 : Int) * 1089752309924579545250161 * 107885478682533374979765939 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH4) = N3.frac (37142464177252634124744735852063532609316343188) (117568449601609730173155406823610758705430982066179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117568449601609730173155406823610758705430982066179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (822979147211268111212087847765275310938016874463253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117568449601609730173155406823610758705430982066179 + (37142464177252634124744735852063532609316343188 : Int) * 7) * (822979147211268111212087847765275310938016874463253 : Int) = (117828446850850498612028619974575203433696196468495 : Int) * 7 * 117568449601609730173155406823610758705430982066179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH4)) = N3.frac (117828446850850498612028619974575203433696196468495) (822979147211268111212087847765275310938016874463253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (822979147211268111212087847765275310938016874463253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822979147211268111212087847765275310938016874463253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117828446850850498612028619974575203433696196468495 : Int) * 822979147211268111212087847765275310938016874463253 = (117828446850850498612028619974575203433696196468495 : Int) * 822979147211268111212087847765275310938016874463253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH4)) = q11EdgeS003G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 3 2 q11EdgeS003G001082P02LogH4 q11EdgeS003G001082P02LogH3 q11EdgeS003G001082P02LogH4_exact hBridge32
theorem q11EdgeS003G001082P02LogH2_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 2 4 = q11EdgeS003G001082P02LogH2 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH2 = N3.frac (898664651596174153689510206568703606905154016551591191783139759826709575008) (4484217133466200103452005481980244414355857333494536472271494086462434168665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH3 = N3.frac (117828446850850498612028619974575203433696196468495) (822979147211268111212087847765275310938016874463253) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (822979147211268111212087847765275310938016874463253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (896843426693240020690401096396048882871171466698907294454298817292486833733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (117828446850850498612028619974575203433696196468495 : Int) * (896843426693240020690401096396048882871171466698907294454298817292486833733 : Int) = (364244980586826599821822034530944806796509970536779465768188506844548255 : Int) * 1089752309924579545250161 * 822979147211268111212087847765275310938016874463253 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH3) = N3.frac (364244980586826599821822034530944806796509970536779465768188506844548255) (896843426693240020690401096396048882871171466698907294454298817292486833733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (896843426693240020690401096396048882871171466698907294454298817292486833733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4484217133466200103452005481980244414355857333494536472271494086462434168665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 896843426693240020690401096396048882871171466698907294454298817292486833733 + (364244980586826599821822034530944806796509970536779465768188506844548255 : Int) * 5) * (4484217133466200103452005481980244414355857333494536472271494086462434168665 : Int) = (898664651596174153689510206568703606905154016551591191783139759826709575008 : Int) * 5 * 896843426693240020690401096396048882871171466698907294454298817292486833733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH3)) = N3.frac (898664651596174153689510206568703606905154016551591191783139759826709575008) (4484217133466200103452005481980244414355857333494536472271494086462434168665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4484217133466200103452005481980244414355857333494536472271494086462434168665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4484217133466200103452005481980244414355857333494536472271494086462434168665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (898664651596174153689510206568703606905154016551591191783139759826709575008 : Int) * 4484217133466200103452005481980244414355857333494536472271494086462434168665 = (898664651596174153689510206568703606905154016551591191783139759826709575008 : Int) * 4484217133466200103452005481980244414355857333494536472271494086462434168665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH3)) = q11EdgeS003G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 2 3 q11EdgeS003G001082P02LogH3 q11EdgeS003G001082P02LogH2 q11EdgeS003G001082P02LogH3_exact hBridge32
theorem q11EdgeS003G001082P02LogH1_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 1 5 = q11EdgeS003G001082P02LogH1 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH1 = N3.frac (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547) (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH2 = N3.frac (898664651596174153689510206568703606905154016551591191783139759826709575008) (4484217133466200103452005481980244414355857333494536472271494086462434168665) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4484217133466200103452005481980244414355857333494536472271494086462434168665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (898664651596174153689510206568703606905154016551591191783139759826709575008 : Int) * (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) = (2778056550206941909828880710937020363504820594550036027718066304875903632726950737181735340388192 : Int) * 1089752309924579545250161 * 4484217133466200103452005481980244414355857333494536472271494086462434168665 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH2) = N3.frac (2778056550206941909828880710937020363504820594550036027718066304875903632726950737181735340388192) (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 + (2778056550206941909828880710937020363504820594550036027718066304875903632726950737181735340388192 : Int) * 3) * (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) = (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547 : Int) * 3 * 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH2)) = N3.frac (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547) (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547 : Int) * 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 = (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547 : Int) * 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH2)) = q11EdgeS003G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 1 4 q11EdgeS003G001082P02LogH2 q11EdgeS003G001082P02LogH1 q11EdgeS003G001082P02LogH2_exact hBridge32
theorem q11EdgeS003G001082P02LogH0_exact : hsum (q11EdgeS003G001082P02LogY ^ 2) 0 6 = q11EdgeS003G001082P02LogH0 := by
  have hBridge1 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt2 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge6 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge8 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P02LogH0 = N3.frac (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468) (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P02LogH1 = N3.frac (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547) (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065) := rfl
  have hInt19 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3091316149213906401649 : Int) * (1631673383016262999995169431218362181988539987208498077350898924146640281777632441705604385837856547 : Int) * (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) = (5044018279160661523543713553092452155926052455714276204569203295921100802332818814718684722525564429657806012931826246003 : Int) * 1089752309924579545250161 * 4886685979398168174256021651522275484875105499841844123969542573525293134434716472905267951492405065 := rfl
  have hBridge23 : ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH1) = N3.frac (5044018279160661523543713553092452155926052455714276204569203295921100802332818814718684722525564429657806012931826246003) (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 + (5044018279160661523543713553092452155926052455714276204569203295921100802332818814718684722525564429657806012931826246003 : Int) * 1) * (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) = (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468 : Int) * 1 * 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH1)) = N3.frac (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468) (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468 : Int) * 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 = (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468 : Int) * 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P02LogY ^ 2) * q11EdgeS003G001082P02LogH1)) = q11EdgeS003G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 0 5 q11EdgeS003G001082P02LogH1 q11EdgeS003G001082P02LogH0 q11EdgeS003G001082P02LogH1_exact hBridge32
theorem q11EdgeS003G001082P02LogP0_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P02LogP0 := by
  have hBridge1 : q11EdgeS003G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P02LogP1_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P02LogP1 := by
  have hBridge1 : q11EdgeS003G001082P02LogP1 = N3.frac (3091316149213906401649) (1089752309924579545250161) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3091316149213906401649 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP0 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3091316149213906401649 : Int) * 1089752309924579545250161 = (3091316149213906401649 : Int) * 1089752309924579545250161 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP0 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 0 q11EdgeS003G001082P02LogP0 q11EdgeS003G001082P02LogP1 q11EdgeS003G001082P02LogP0_exact hBridge19
theorem q11EdgeS003G001082P02LogP2_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P02LogP2 := by
  have hBridge1 : q11EdgeS003G001082P02LogP2 = N3.frac (9556235534390694828629823808068423309919201) (1187560096985956870435913200238492512176070525921) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP1 = N3.frac (3091316149213906401649) (1089752309924579545250161) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1187560096985956870435913200238492512176070525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3091316149213906401649 : Int) * (3091316149213906401649 : Int) * (1187560096985956870435913200238492512176070525921 : Int) = (9556235534390694828629823808068423309919201 : Int) * 1089752309924579545250161 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP1 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (9556235534390694828629823808068423309919201) (1187560096985956870435913200238492512176070525921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1187560096985956870435913200238492512176070525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187560096985956870435913200238492512176070525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9556235534390694828629823808068423309919201 : Int) * 1187560096985956870435913200238492512176070525921 = (9556235534390694828629823808068423309919201 : Int) * 1187560096985956870435913200238492512176070525921 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP1 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 1 q11EdgeS003G001082P02LogP1 q11EdgeS003G001082P02LogP2 q11EdgeS003G001082P02LogP1_exact hBridge19
theorem q11EdgeS003G001082P02LogP3_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P02LogP3 := by
  have hBridge1 : q11EdgeS003G001082P02LogP3 = N3.frac (29541345233153739755545984001407671790750044779882679614843162449) (1294146358864704214560463342562841100824201250647773873671426864779923281) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP2 = N3.frac (9556235534390694828629823808068423309919201) (1187560096985956870435913200238492512176070525921) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1187560096985956870435913200238492512176070525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1294146358864704214560463342562841100824201250647773873671426864779923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9556235534390694828629823808068423309919201 : Int) * (3091316149213906401649 : Int) * (1294146358864704214560463342562841100824201250647773873671426864779923281 : Int) = (29541345233153739755545984001407671790750044779882679614843162449 : Int) * 1187560096985956870435913200238492512176070525921 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP2 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (29541345233153739755545984001407671790750044779882679614843162449) (1294146358864704214560463342562841100824201250647773873671426864779923281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1294146358864704214560463342562841100824201250647773873671426864779923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1294146358864704214560463342562841100824201250647773873671426864779923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29541345233153739755545984001407671790750044779882679614843162449 : Int) * 1294146358864704214560463342562841100824201250647773873671426864779923281 = (29541345233153739755545984001407671790750044779882679614843162449 : Int) * 1294146358864704214560463342562841100824201250647773873671426864779923281 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP2 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 2 q11EdgeS003G001082P02LogP2 q11EdgeS003G001082P02LogP3 q11EdgeS003G001082P02LogP2_exact hBridge19
theorem q11EdgeS003G001082P02LogP4_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P02LogP4 := by
  have hBridge1 : q11EdgeS003G001082P02LogP4 = N3.frac (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401) (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP3 = N3.frac (29541345233153739755545984001407671790750044779882679614843162449) (1294146358864704214560463342562841100824201250647773873671426864779923281) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1294146358864704214560463342562841100824201250647773873671426864779923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29541345233153739755545984001407671790750044779882679614843162449 : Int) * (3091316149213906401649 : Int) * (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 : Int) = (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401 : Int) * 1294146358864704214560463342562841100824201250647773873671426864779923281 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP3 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401) (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401 : Int) * 1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 = (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401 : Int) * 1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP3 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 3 q11EdgeS003G001082P02LogP3 q11EdgeS003G001082P02LogP4 q11EdgeS003G001082P02LogP3_exact hBridge19
theorem q11EdgeS003G001082P02LogP5_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P02LogP5 := by
  have hBridge1 : q11EdgeS003G001082P02LogP5 = N3.frac (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249) (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP4 = N3.frac (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401) (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91321637588751408764757368062763412868331399873986623980408088441615115029957148478401 : Int) * (3091316149213906401649 : Int) * (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 : Int) = (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249 : Int) * 1410298983953295288385576234205562910497865945120301334478944465663865262463121637202097532898241 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP4 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249) (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249 : Int) * 1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 = (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249 : Int) * 1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP4 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 4 q11EdgeS003G001082P02LogP4 q11EdgeS003G001082P02LogP5 q11EdgeS003G001082P02LogP4_exact hBridge19
theorem q11EdgeS003G001082P02LogP6_exact : (q11EdgeS003G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P02LogP6 := by
  have hBridge1 : q11EdgeS003G001082P02LogP6 = N3.frac (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601) (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961) := rfl
  have hBridge2 : q11EdgeS003G001082P02LogP5 = N3.frac (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249) (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801) := rfl
  have hBridge3 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hInt4 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge8 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge10 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge9.trans hBridge8
  have hInt11 : (1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282304053050766933550298468686806152295092862748106727294509594185791756407719589151139139467428573507283249 : Int) * (3091316149213906401649 : Int) * (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 : Int) = (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601 : Int) * 1536876575447391081927304446631957124182226681849406104287590864132643375912429725273242866646068973685261116007701866801 * 1089752309924579545250161 := rfl
  have hBridge15 : (q11EdgeS003G001082P02LogP5 * (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601) (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601 : Int) * 1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 = (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601 : Int) * 1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 := rfl
  have hBridge19 : (q11EdgeS003G001082P02LogP5 * (q11EdgeS003G001082P02LogY ^ 2)) = q11EdgeS003G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02LogY ^ 2) 5 q11EdgeS003G001082P02LogP5 q11EdgeS003G001082P02LogP6 q11EdgeS003G001082P02LogP5_exact hBridge19
def q11EdgeS003G001082P02LogPositive : QI := ⟨((175876757711 : Rat) / 137438953472), ((1407014061691 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P02LogPositive_exact : logPos q11EdgeS003G001082P02LogArgument q11EdgeS003G001082P02LogK = q11EdgeS003G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P02LogArgument q11EdgeS003G001082P02LogK q11EdgeS003G001082P02LogDown q11EdgeS003G001082P02LogUp q11EdgeS003G001082P02LogY q11EdgeS003G001082P02LogH0 q11EdgeS003G001082P02LogP6 q11EdgeS003G001082P02LogPositive
    q11EdgeS003G001082P02LogDown_exact q11EdgeS003G001082P02LogUp_exact q11EdgeS003G001082P02LogY_exact q11EdgeS003G001082P02LogH0_exact q11EdgeS003G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02LogDown = N3.frac (494156208231) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P02LogUp = N3.frac (988312416463) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P02LogY = N3.frac (-55599605657) (1043912022119) := rfl
  have hBridge7 : q11EdgeS003G001082P02LogH0 = N3.frac (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468) (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465) := rfl
  have hBridge8 : q11EdgeS003G001082P02LogP6 = N3.frac (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601) (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (494156208231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494156208230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1043912022119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043912022118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55599605657 : Int) * 1 < (0 : Int) * 1043912022119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55599605656 rfl
  have hBridge16 : q11EdgeS003G001082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082P02LogY) = N3.frac (55599605657) (1043912022119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55599605657) (1043912022119))
  have hInt18 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55599605657 : Int) * (5330321352204370760401653621132823887447341505063906427561071547515530398338901816886505217651154558249087572979618794711468 : Int) * (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) = (-296363765207650021950153172265691089760901940034562065956343214326226228230839068861330513626277149229407305437726013484143257895574476 : Int) * 1043912022119 * 5325277333925210098878109907579731435291415452608192151356502344219609297536568998071786532928628993819429766966686968465465 := rfl
  have hBridge22 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0) = N3.frac (-296363765207650021950153172265691089760901940034562065956343214326226228230839068861330513626277149229407305437726013484143257895574476) (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-296363765207650021950153172265691089760901940034562065956343214326226228230839068861330513626277149229407305437726013484143257895574476 : Int) * (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) = (-592727530415300043900306344531382179521803880069124131912686428652452456461678137722661027252554298458814610875452026968286515791148952 : Int) * 1 * 5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) = N3.frac (-592727530415300043900306344531382179521803880069124131912686428652452456461678137722661027252554298458814610875452026968286515791148952) (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1748359302624923939965068178882833728942721432491618267755119310752371699960293883743485186701750083366098711497572360023264180658114726905105883032391932359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55599605657 : Int) * (872691078184375182678265515496992919609123586467701242331806335064952843300647760781784459422754040519902281148756152287403677601 : Int) * (1748359302624923939965068178882833728942721432491618267755119310752371699960293883743485186701750083366098711497572360023264180658114726905105883032391932359 : Int) = (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 1043912022119 * 1674814798162771784789061789819042218056049371316607361159830607616425991934729525227416504644571972668971376928892927500672008053121892245804961 := rfl
  have hBridge32 : ((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) = N3.frac (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857) (1748359302624923939965068178882833728942721432491618267755119310752371699960293883743485186701750083366098711497572360023264180658114726905105883032391932359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1043912022119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55599605657 : Int) * (-55599605657 : Int) * (1089752309924579545250161 : Int) = (3091316149213906401649 : Int) * 1043912022119 * 1043912022119 := rfl
  have hBridge37 : (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) = N3.frac (3091316149213906401649) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082P02LogY ^ 2) = (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogY) := pow_two q11EdgeS003G001082P02LogY
  have hBridge39 : (q11EdgeS003G001082P02LogY ^ 2) = N3.frac (3091316149213906401649) (1089752309924579545250161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1089752309924579545250161 - (3091316149213906401649 : Int) * 1) * (1089752309924579545250161 : Int) = (1086660993775365638848512 : Int) * 1 * 1089752309924579545250161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2)) = N3.frac (1086660993775365638848512) (1089752309924579545250161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1748359302624923939965068178882833728942721432491618267755119310752371699960293883743485186701750083366098711497572360023264180658114726905105883032391932359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1089752309924579545250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1743399706487700018220162910122111538836725685035993298511263517182872425278889398122036758514360159119288868407440672043123188412819011877458919963731427328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1086660993775365638848512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 1089752309924579545250161 * (1743399706487700018220162910122111538836725685035993298511263517182872425278889398122036758514360159119288868407440672043123188412819011877458919963731427328 : Int) = (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 1748359302624923939965068178882833728942721432491618267755119310752371699960293883743485186701750083366098711497572360023264180658114726905105883032391932359 * (1086660993775365638848512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))) = N3.frac (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857) (1743399706487700018220162910122111538836725685035993298511263517182872425278889398122036758514360159119288868407440672043123188412819011877458919963731427328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1743399706487700018220162910122111538836725685035993298511263517182872425278889398122036758514360159119288868407440672043123188412819011877458919963731427328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * (871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 : Int) = (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 1 * 1743399706487700018220162910122111538836725685035993298511263517182872425278889398122036758514360159119288868407440672043123188412819011877458919963731427328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2)))) = N3.frac (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857) (871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G001082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((988312416463 : Int) * 549755813888 - (494156208231 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988312416462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (494156208231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (988312416462 : Int) = (1 : Int) * 1099511627776 * (494156208231 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) / q11EdgeS003G001082P02LogDown) = N3.frac (1) (988312416462) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-592727530415300043900306344531382179521803880069124131912686428652452456461678137722661027252554298458814610875452026968286515791148952 : Int) * 871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 - (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335) * (15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840 : Int) = (-1703952082643144297972697081095711003088631592860080376357172815257618805248295841203823632066609919683884522783286837543223082449334397304408880181311672853 : Int) * 5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 * 871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) = N3.frac (-1703952082643144297972697081095711003088631592860080376357172815257618805248295841203823632066609919683884522783286837543223082449334397304408880181311672853) (15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1703952082643144297972697081095711003088631592860080376357172815257618805248295841203823632066609919683884522783286837543223082449334397304408880181311672853 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840) * (1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000 : Int) = (1950325529251885968150864530186379972543641535282670401990321153835395303253417579860947600687585450198602910103197983857076706224397446825436310021299332302497234799655931 : Int) * 15981163976137250167018160009452689106003318779496605236353248907509663898389819482785336953048301458593481293734872827061962560450840942210040099667538083840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogK : Rat) * L2.lo)) = N3.frac (1950325529251885968150864530186379972543641535282670401990321153835395303253417579860947600687585450198602910103197983857076706224397446825436310021299332302497234799655931) (1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-592727530415300043900306344531382179521803880069124131912686428652452456461678137722661027252554298458814610875452026968286515791148952 : Int) * 871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 + (48521279807433415695848899766374628699588373986981730640937427378105789568816929792127285972676042505809966092045587023232283002987163788857 : Int) * 5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335) * (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) = (-5111856247929427556577312425611406465886920477371084174350379877782485912627875931974618326337552625050196573985184873533399122333430636362096311955918244289 : Int) * 5559121030002343273831767646926285647834011705173941481347471271013456132803532868126484491512437272044373281185695142160869554567620335 * 871699853243850009110081455061055769418362842517996649255631758591436212639444699061018379257180079559644434203720336021561594206409505938729459981865713664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) = N3.frac (-5111856247929427556577312425611406465886920477371084174350379877782485912627875931974618326337552625050196573985184873533399122333430636362096311955918244289) (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988312416462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5111856247929427556577312425611406465886920477371084174350379877782485912627875931974618326337552625050196573985184873533399122333430636362096311955918244289 : Int) * 988312416462 + (1 : Int) * 47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520) * (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) = (-5111856247880917094571743614610572404376989258516072103726474815882691254857610846277964497335669538457186577468243589361190822166102117235157865206722939329 : Int) * 47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 * 988312416462 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) / q11EdgeS003G001082P02LogDown)) = N3.frac (-5111856247880917094571743614610572404376989258516072103726474815882691254857610846277964497335669538457186577468243589361190822166102117235157865206722939329) (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5111856247880917094571743614610572404376989258516072103726474815882691254857610846277964497335669538457186577468243589361190822166102117235157865206722939329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520) * (4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000 : Int) = (5850976587760284731639391172473410710200181815637371744451823555821442485564524072397876178971487728911846767857650242390401958668033945819215934487031572812648816577580047 : Int) * 47943491928411750501054480028358067318009956338489815709059746722528991695169458448356010859144904375780443881204618481185887681352522826630120299002614251520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) / q11EdgeS003G001082P02LogDown)) + ((q11EdgeS003G001082P02LogK : Rat) * L2.hi)) = N3.frac (5850976587760284731639391172473410710200181815637371744451823555821442485564524072397876178971487728911846767857650242390401958668033945819215934487031572812648816577580047) (4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407014061688 : Int) * 1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000 ≤ (1950325529251885968150864530186379972543641535282670401990321153835395303253417579860947600687585450198602910103197983857076706224397446825436310021299332302497234799655931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1475799783649068886076920412631409821797160866127108501861582047259070868465427858314632923794012389947271154341342004499136547697719239660275526714880664308565938542739456 rfl
  have hInt115 : (1950325529251885968150864530186379972543641535282670401990321153835395303253417579860947600687585450198602910103197983857076706224397446825436310021299332302497234799655931 : Int) * 1099511627776 < ((1407014061688 : Int)+1) * 1524082563031888024045768738694447432136852148008022807727169886351553335036260555532964415840940614566181306241500170427509552044948667737010965315584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48282779382819137968848326063037610339691281880914305865587839092482466570832697218331492046928224618910151900158165928373004347229428076735438600703335691434061457260543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogK : Rat) * L2.lo))) = N3.frac (1407014061688) 1099511627776 := root129_rdn_cert (1407014061688 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407014061691 : Int)-1) * 4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000 < (5850976587760284731639391172473410710200181815637371744451823555821442485564524072397876178971487728911846767857650242390401958668033945819215934487031572812648816577580047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370154264349938621136726027605184823294097461563557180310368597310202112209112810435481035731445914040705769039499251921665264692124801630390702410086997455090863908585471 rfl
  have hInt119 : (5850976587760284731639391172473410710200181815637371744451823555821442485564524072397876178971487728911846767857650242390401958668033945819215934487031572812648816577580047 : Int) * 1099511627776 ≤ (1407014061691 : Int) * 4572247689095664072137306216083342296410556444024068423181509659054660005108781666598893247522821843698543918724500511282528656134846003211032895946752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4202093424745725451000580188478157473116458982460511242871141061744457892899668856163412211791375929657838149685001259360863391442721201580642193536665002544909136091414528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) / q11EdgeS003G001082P02LogDown)) + ((q11EdgeS003G001082P02LogK : Rat) * L2.hi))) = N3.frac (1407014061691) 1099511627776 := root129_rup_cert (1407014061691 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082P02LogPositive.lo = N3.frac (175876757711) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G001082P02LogPositive.hi = N3.frac (1407014061691) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407014061688 : Int) * 137438953472 = (175876757711 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogK : Rat) * L2.lo))) = q11EdgeS003G001082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407014061691 : Int) * 1099511627776 = (1407014061691 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082P02LogY * q11EdgeS003G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P02LogY) * q11EdgeS003G001082P02LogP6) / ((1 : Rat) - (q11EdgeS003G001082P02LogY ^ 2))))) + ((q11EdgeS003G001082P02LogUp - q11EdgeS003G001082P02LogDown) / q11EdgeS003G001082P02LogDown)) + ((q11EdgeS003G001082P02LogK : Rat) * L2.hi))) = q11EdgeS003G001082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082P02LogValue : QI := ⟨((175876757711 : Rat) / 137438953472), ((1407014061691 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P02LogValue_exact : logI q11EdgeS003G001082P02LogArgument = q11EdgeS003G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P02LogArgument q11EdgeS003G001082P02LogK q11EdgeS003G001082P02LogPositive q11EdgeS003G001082P02LogValue q11EdgeS003G001082P02LogK_exact q11EdgeS003G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02LogArgument = N3.frac (91463625697722965227250876603367520608314921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (91463625697722965227250876603367520608314921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91463625697722965227250876603367520608314920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P02LogPositive.lo = N3.frac (175876757711) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G001082P02LogPositive.hi = N3.frac (1407014061691) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082P02LogValue.lo = N3.frac (175876757711) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G001082P02LogValue.hi = N3.frac (1407014061691) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (175876757711 : Int) * 137438953472 = (175876757711 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G001082P02LogPositive.lo = q11EdgeS003G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1407014061691 : Int) * 1099511627776 = (1407014061691 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082P02LogPositive.hi = q11EdgeS003G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P02AtanMagnitude : Rat := ((9503603237475058099661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082P02AtanReduced : Rat := ((1070117377850000000000 : Rat) / 9503603237475058099661)
def q11EdgeS003G001082P02AtanRatio : Rat := ((1070117377850000000000 : Rat) / 9503603237475058099661)
def q11EdgeS003G001082P02AtanDown : Rat := ((123806357507 : Rat) / 1099511627776)
def q11EdgeS003G001082P02AtanUp : Rat := ((30951589377 : Rat) / 274877906944)
def q11EdgeS003G001082P02AtanIndex : Nat := 0
theorem q11EdgeS003G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P02AtanArgument = q11EdgeS003G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P02AtanArgument = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (9503603237475058099661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503603237475058099661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P02AtanMagnitude = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9503603237475058099661 : Int) * 1070117377850000000000 = (9503603237475058099661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P02AtanArgument = q11EdgeS003G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P02AtanMagnitude = q11EdgeS003G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P02AtanMagnitude = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (9503603237475058099661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8433485859625058099660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (9503603237475058099661 : Int) = (1070117377850000000000 : Int) * 1 * (9503603237475058099661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P02AtanMagnitude) = N3.frac (1070117377850000000000) (9503603237475058099661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P02AtanReduced = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hInt14 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 9503603237475058099661 = (1070117377850000000000 : Int) * 9503603237475058099661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P02AtanMagnitude) = q11EdgeS003G001082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P02AtanIndex_exact : atIdx q11EdgeS003G001082P02AtanReduced = q11EdgeS003G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P02AtanReduced = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9503603237475058099661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503603237475058099660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 9503603237475058099661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942664214675058099660 rfl
  have hBridge13 : q11EdgeS003G001082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082P02AtanIndex]
theorem q11EdgeS003G001082P02AtanRatio_exact : (q11EdgeS003G001082P02AtanReduced - (q11EdgeS003G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P02AtanReduced * ((q11EdgeS003G001082P02AtanIndex : Rat) / 4)) = q11EdgeS003G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P02AtanReduced = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 9503603237475058099661) * (9503603237475058099661 : Int) = (1070117377850000000000 : Int) * 9503603237475058099661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082P02AtanReduced - ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (9503603237475058099661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9503603237475058099661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082P02AtanReduced * ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P02AtanReduced * ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (9503603237475058099661 : Int) = (1070117377850000000000 : Int) * 9503603237475058099661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P02AtanReduced - ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P02AtanReduced * ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (9503603237475058099661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P02AtanRatio = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hInt35 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9503603237475058099661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 9503603237475058099661 = (1070117377850000000000 : Int) * 9503603237475058099661 := rfl
  have hBridge38 : ((q11EdgeS003G001082P02AtanReduced - ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P02AtanReduced * ((q11EdgeS003G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P02AtanDown_exact : rdn q11EdgeS003G001082P02AtanRatio = q11EdgeS003G001082P02AtanDown := by
  have hBridge1 : q11EdgeS003G001082P02AtanRatio = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hInt2 : 0 < (9503603237475058099661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123806357507 : Int) * 9503603237475058099661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7718684079374198494873 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((123806357507 : Int)+1) * 9503603237475058099661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784919158100859604787 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P02AtanRatio) = N3.frac (123806357507) 1099511627776 := root129_rdn_cert (123806357507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123806357507 : Int) * 1099511627776 = (123806357507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P02AtanRatio) = q11EdgeS003G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P02AtanUp_exact : rup q11EdgeS003G001082P02AtanRatio = q11EdgeS003G001082P02AtanUp := by
  have hBridge1 : q11EdgeS003G001082P02AtanRatio = N3.frac (1070117377850000000000) (9503603237475058099661) := rfl
  have hInt2 : 0 < (9503603237475058099661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123806357508 : Int)-1) * 9503603237475058099661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7718684079374198494872 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (123806357508 : Int) * 9503603237475058099661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1784919158100859604788 rfl
  have hBridge5 : (rup q11EdgeS003G001082P02AtanRatio) = N3.frac (123806357508) 1099511627776 := root129_rup_cert (123806357508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P02AtanUp = N3.frac (30951589377) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123806357508 : Int) * 274877906944 = (30951589377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P02AtanRatio) = q11EdgeS003G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P02AtanH0 : Rat := ((1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G001082P02AtanH1 : Rat := ((349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G001082P02AtanH2 : Rat := ((173349183649862527403746483194347253641991043515662923232302890231854698459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G001082P02AtanH3 : Rat := ((143276620550705305326126787924587188512984629113839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G001082P02AtanH4 : Rat := ((13160231888328561064472495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P02AtanP1 : Rat := ((15328014159151095255049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082P02AtanP2 : Rat := ((234948018063136457698520406253680322359992401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082P02AtanP3 : Rat := ((3601286547536242910264532002467692467326478740562301348422796882649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082P02AtanP4 : Rat := ((55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082P02AtanP5 : Rat := ((846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082P02AtanP6 : Rat := ((12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082P02AtanH6_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 6 0 = q11EdgeS003G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P02AtanH5_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 5 1 = q11EdgeS003G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15328014159151095255049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH6)) = q11EdgeS003G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 5 0 q11EdgeS003G001082P02AtanH6 q11EdgeS003G001082P02AtanH5 q11EdgeS003G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf4601e95a455d48 : q11EdgeS003G001082P02AtanH4 = N3.frac (13160231888328561064472495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanH4_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 4 2 = q11EdgeS003G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH4 = N3.frac (13160231888328561064472495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf4601e95a455d48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15328014159151095255049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15328014159151095255049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH5) = N3.frac (-15328014159151095255049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15328014159151095255049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160231888328561064472495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH5)) = N3.frac (13160231888328561064472495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160231888328561064472495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160231888328561064472495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH5)) = q11EdgeS003G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 4 1 q11EdgeS003G001082P02AtanH5 q11EdgeS003G001082P02AtanH4 q11EdgeS003G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3aab080db774c6b : q11EdgeS003G001082P02AtanH3 = N3.frac (143276620550705305326126787924587188512984629113839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanH3_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 3 3 = q11EdgeS003G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH3 = N3.frac (143276620550705305326126787924587188512984629113839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3aab080db774c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH4 = N3.frac (13160231888328561064472495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf4601e95a455d48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15328014159151095255049 : Int) * (13160231888328561064472495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-201720220722011939434001502046404347564670377255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH4) = N3.frac (-201720220722011939434001502046404347564670377255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-201720220722011939434001502046404347564670377255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143276620550705305326126787924587188512984629113839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH4)) = N3.frac (143276620550705305326126787924587188512984629113839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143276620550705305326126787924587188512984629113839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143276620550705305326126787924587188512984629113839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH4)) = q11EdgeS003G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 3 2 q11EdgeS003G001082P02AtanH4 q11EdgeS003G001082P02AtanH3 q11EdgeS003G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35407ad218eac181 : q11EdgeS003G001082P02AtanH2 = N3.frac (173349183649862527403746483194347253641991043515662923232302890231854698459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanH2_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 2 4 = q11EdgeS003G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH2 = N3.frac (173349183649862527403746483194347253641991043515662923232302890231854698459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35407ad218eac181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH3 = N3.frac (143276620550705305326126787924587188512984629113839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3aab080db774c6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15328014159151095255049 : Int) * (143276620550705305326126787924587188512984629113839 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-313735152639504244999993875840335884985972455004670724347224739222931873 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH3) = N3.frac (-313735152639504244999993875840335884985972455004670724347224739222931873) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-313735152639504244999993875840335884985972455004670724347224739222931873 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173349183649862527403746483194347253641991043515662923232302890231854698459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH3)) = N3.frac (173349183649862527403746483194347253641991043515662923232302890231854698459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173349183649862527403746483194347253641991043515662923232302890231854698459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173349183649862527403746483194347253641991043515662923232302890231854698459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH3)) = q11EdgeS003G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 2 3 q11EdgeS003G001082P02AtanH3 q11EdgeS003G001082P02AtanH2 q11EdgeS003G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00f09a22d945f7af : q11EdgeS003G001082P02AtanH1 = N3.frac (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanH1_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 1 5 = q11EdgeS003G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH1 = N3.frac (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00f09a22d945f7af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH2 = N3.frac (173349183649862527403746483194347253641991043515662923232302890231854698459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35407ad218eac181
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15328014159151095255049 : Int) * (173349183649862527403746483194347253641991043515662923232302890231854698459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2657098741462376357564263523341267079263589722483375756432241494662589323485429417388971592269491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH2) = N3.frac (-2657098741462376357564263523341267079263589722483375756432241494662589323485429417388971592269491) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2657098741462376357564263523341267079263589722483375756432241494662589323485429417388971592269491 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH2)) = N3.frac (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH2)) = q11EdgeS003G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 1 4 q11EdgeS003G001082P02AtanH2 q11EdgeS003G001082P02AtanH1 q11EdgeS003G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25d618ea1e623388 : q11EdgeS003G001082P02AtanH0 = N3.frac (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanH0_exact : hsum (-q11EdgeS003G001082P02AtanDown ^ 2) 0 6 = q11EdgeS003G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge8 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (-15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P02AtanH0 = N3.frac (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25d618ea1e623388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P02AtanH1 = N3.frac (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00f09a22d945f7af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15328014159151095255049 : Int) * (349780762185487787237614317994634831830182656466364331284829623796003665430320261336399772752265549 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5361444475377818800573381655462033170871317182001666049121476803173025173203815687044049083055484391651337494818731006901 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH1) = N3.frac (-5361444475377818800573381655462033170871317182001666049121476803173025173203815687044049083055484391651337494818731006901) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5361444475377818800573381655462033170871317182001666049121476803173025173203815687044049083055484391651337494818731006901 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH1)) = N3.frac (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P02AtanDown ^ 2)) * q11EdgeS003G001082P02AtanH1)) = q11EdgeS003G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P02AtanDown ^ 2) 0 5 q11EdgeS003G001082P02AtanH1 q11EdgeS003G001082P02AtanH0 q11EdgeS003G001082P02AtanH1_exact hBridge33
theorem q11EdgeS003G001082P02AtanP0_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ce9852fd25ef63b : q11EdgeS003G001082P02AtanP1 = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP1_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP1 = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ce9852fd25ef63b
  have hBridge2 : q11EdgeS003G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP0 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15328014159151095255049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15328014159151095255049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP0 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 0 q11EdgeS003G001082P02AtanP0 q11EdgeS003G001082P02AtanP1 q11EdgeS003G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39cafa1f3f0e9379 : q11EdgeS003G001082P02AtanP2 = N3.frac (234948018063136457698520406253680322359992401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP2_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP2 = N3.frac (234948018063136457698520406253680322359992401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39cafa1f3f0e9379
  have hBridge2 : q11EdgeS003G001082P02AtanP1 = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ce9852fd25ef63b
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15328014159151095255049 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (234948018063136457698520406253680322359992401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP1 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (234948018063136457698520406253680322359992401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234948018063136457698520406253680322359992401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (234948018063136457698520406253680322359992401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP1 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 1 q11EdgeS003G001082P02AtanP1 q11EdgeS003G001082P02AtanP2 q11EdgeS003G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54aa0b45ea1e0a58 : q11EdgeS003G001082P02AtanP3 = N3.frac (3601286547536242910264532002467692467326478740562301348422796882649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP3_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP3 = N3.frac (3601286547536242910264532002467692467326478740562301348422796882649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54aa0b45ea1e0a58
  have hBridge2 : q11EdgeS003G001082P02AtanP2 = N3.frac (234948018063136457698520406253680322359992401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39cafa1f3f0e9379
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234948018063136457698520406253680322359992401 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3601286547536242910264532002467692467326478740562301348422796882649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP2 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (3601286547536242910264532002467692467326478740562301348422796882649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3601286547536242910264532002467692467326478740562301348422796882649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3601286547536242910264532002467692467326478740562301348422796882649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP2 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 2 q11EdgeS003G001082P02AtanP2 q11EdgeS003G001082P02AtanP3 q11EdgeS003G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e7f7390b488ccfe : q11EdgeS003G001082P02AtanP4 = N3.frac (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP4_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP4 = N3.frac (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7f7390b488ccfe
  have hBridge2 : q11EdgeS003G001082P02AtanP3 = N3.frac (3601286547536242910264532002467692467326478740562301348422796882649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54aa0b45ea1e0a58
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3601286547536242910264532002467692467326478740562301348422796882649 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP3 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP3 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 3 q11EdgeS003G001082P02AtanP3 q11EdgeS003G001082P02AtanP4 q11EdgeS003G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d93ffa3e42c9b51 : q11EdgeS003G001082P02AtanP5 = N3.frac (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP5_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP5 = N3.frac (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d93ffa3e42c9b51
  have hBridge2 : q11EdgeS003G001082P02AtanP4 = N3.frac (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7f7390b488ccfe
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55200571191795895203602634254431050562209389701684633094705760159539272536060772777744801 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP4 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP4 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 4 q11EdgeS003G001082P02AtanP4 q11EdgeS003G001082P02AtanP5 q11EdgeS003G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f484be00ae8a3fa : q11EdgeS003G001082P02AtanP6 = N3.frac (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanP6_exact : (q11EdgeS003G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P02AtanP6 = N3.frac (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f484be00ae8a3fa
  have hBridge2 : q11EdgeS003G001082P02AtanP5 = N3.frac (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d93ffa3e42c9b51
  have hBridge3 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123806357507 : Int) * (123806357507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15328014159151095255049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P02AtanDown ^ 2) = (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanDown) := pow_two q11EdgeS003G001082P02AtanDown
  have hBridge10 : (q11EdgeS003G001082P02AtanDown ^ 2) = N3.frac (15328014159151095255049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (846115136821075530701976248343757167313111959213252884806288553326684621352214372535922093329254745898128750249 : Int) * (15328014159151095255049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P02AtanP5 * (q11EdgeS003G001082P02AtanDown ^ 2)) = N3.frac (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P02AtanP5 * (q11EdgeS003G001082P02AtanDown ^ 2)) = q11EdgeS003G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P02AtanDown ^ 2) 5 q11EdgeS003G001082P02AtanP5 q11EdgeS003G001082P02AtanP6 q11EdgeS003G001082P02AtanP5_exact hBridge19
def q11EdgeS003G001082P02AtanSeries : QI := ⟨((2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Rat) / (6435 * 2 ^ 520)), ((2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G001082P02AtanShifted : QI := ⟨((2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Rat) / (6435 * 2 ^ 520)), ((2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G001082P02AtanPositive : QI := ⟨((614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Rat) / (122737884521484375 * 2 ^ 520)), ((614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G001082P02AtanValue : QI := ⟨((25059715191 : Rat) / 17179869184), ((801910886113 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_141b9874d12ca25e : q11EdgeS003G001082P02AtanSeries.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d904ec2de9ebd34 : q11EdgeS003G001082P02AtanSeries.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanSeries_exact : atser q11EdgeS003G001082P02AtanRatio = q11EdgeS003G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P02AtanRatio q11EdgeS003G001082P02AtanDown q11EdgeS003G001082P02AtanUp q11EdgeS003G001082P02AtanH0 q11EdgeS003G001082P02AtanP6 q11EdgeS003G001082P02AtanSeries
    q11EdgeS003G001082P02AtanDown_exact q11EdgeS003G001082P02AtanUp_exact q11EdgeS003G001082P02AtanH0_exact q11EdgeS003G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02AtanDown = N3.frac (123806357507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P02AtanUp = N3.frac (30951589377) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G001082P02AtanH0 = N3.frac (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25d618ea1e623388
  have hBridge7 : q11EdgeS003G001082P02AtanP6 = N3.frac (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f484be00ae8a3fa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123806357507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123806357507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (123806357507 : Int) * (1272852245177641933079106608486028844622333050268463972802054904684447547725132575654630400790612742169120732631691278214219 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (157587200120050753890026442082387567152026720017959252944480734073605522116447208230468895960233296606579776080044931348643398044792033 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) = N3.frac (157587200120050753890026442082387567152026720017959252944480734073605522116447208230468895960233296606579776080044931348643398044792033) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123806357507 : Int) * (12969264797465511966607131082284718291084952250195067136277605447641789614538280278514713404550974843650442382786218225681712277257201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) = N3.frac (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat)) = N3.frac (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((157587200120050753890026442082387567152026720017959252944480734073605522116447208230468895960233296606579776080044931348643398044792033 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) - ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat))) = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((157587200120050753890026442082387567152026720017959252944480734073605522116447208230468895960233296606579776080044931348643398044792033 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1605677434117965122040549116588953667108845689195674592361851909248630175090806052898760138723483112298350098581935476401269278990016132396157907 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2476646055857585117717337200610049589529470032600348871717424151426964537141850055110981633172188867563166522948618659356949188704448015234183861514783507209469 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) + ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat))) = N3.frac (2476646055857585117717337200610049589529470032600348871717424151426964537141850055110981633172188867563166522948618659356949188704448015234183861514783507209469) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30951589377 : Int) * 1099511627776 - (123806357507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082P02AtanUp - q11EdgeS003G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2476646055857585117717337200610049589529470032600348871717424151426964537141850055110981633172188867563166522948618659356949188704448015234183861514783507209469 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) + ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P02AtanUp - q11EdgeS003G001082P02AtanDown)) = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082P02AtanSeries.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_141b9874d12ca25e
  have hBridge52 : q11EdgeS003G001082P02AtanSeries.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d904ec2de9ebd34
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) - ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat))) = q11EdgeS003G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanH0) + ((q11EdgeS003G001082P02AtanDown * q11EdgeS003G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P02AtanUp - q11EdgeS003G001082P02AtanDown)) = q11EdgeS003G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d33cd497d5336db : q11EdgeS003G001082P02AtanShifted.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14f2227b5cc3cedf : q11EdgeS003G001082P02AtanShifted.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanShifted_exact : atanS q11EdgeS003G001082P02AtanReduced = q11EdgeS003G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P02AtanReduced q11EdgeS003G001082P02AtanRatio q11EdgeS003G001082P02AtanIndex q11EdgeS003G001082P02AtanSeries q11EdgeS003G001082P02AtanShifted
    q11EdgeS003G001082P02AtanIndex_exact q11EdgeS003G001082P02AtanRatio_exact q11EdgeS003G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02AtanSeries.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_141b9874d12ca25e
  have hBridge5 : q11EdgeS003G001082P02AtanSeries.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d904ec2de9ebd34
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082P02AtanSeries.lo) = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082P02AtanSeries.hi) = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082P02AtanShifted.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d33cd497d5336db
  have hBridge17 : q11EdgeS003G001082P02AtanShifted.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f2227b5cc3cedf
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082P02AtanSeries.lo) = q11EdgeS003G001082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082P02AtanSeries.hi) = q11EdgeS003G001082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6653e8129cbae2ab : q11EdgeS003G001082P02AtanPositive.lo = N3.frac (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47ad8a91a60888e3 : q11EdgeS003G001082P02AtanPositive.hi = N3.frac (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P02AtanPositive_exact : atanP q11EdgeS003G001082P02AtanMagnitude = q11EdgeS003G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P02AtanMagnitude q11EdgeS003G001082P02AtanReduced q11EdgeS003G001082P02AtanShifted q11EdgeS003G001082P02AtanPositive
    q11EdgeS003G001082P02AtanReduced_exact q11EdgeS003G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02AtanMagnitude = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (9503603237475058099661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8433485859625058099660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P02AtanShifted.lo = N3.frac (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d33cd497d5336db
  have hBridge24 : q11EdgeS003G001082P02AtanShifted.hi = N3.frac (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f2227b5cc3cedf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2476646055877673569638620610618990167703189057777841100765473240782743212177039322250286824937663037336380093783032145658715440322780222957680081630729484492029 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P02AtanShifted.hi) = N3.frac (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2476646055855995497057560415139229445904046968469911114485120433580526303751693911237641735179819095025830274667443292759353072582810758647983745543711310881539 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P02AtanShifted.lo) = N3.frac (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P02AtanPositive.lo = N3.frac (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6653e8129cbae2ab
  have hBridge46 : q11EdgeS003G001082P02AtanPositive.hi = N3.frac (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ad8a91a60888e3
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P02AtanShifted.hi) = q11EdgeS003G001082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P02AtanShifted.lo) = q11EdgeS003G001082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P02AtanValue_exact : atanI q11EdgeS003G001082P02AtanArgument = q11EdgeS003G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P02AtanArgument q11EdgeS003G001082P02AtanMagnitude q11EdgeS003G001082P02AtanPositive q11EdgeS003G001082P02AtanValue
    q11EdgeS003G001082P02AtanMagnitude_exact q11EdgeS003G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02AtanArgument = N3.frac (9503603237475058099661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (9503603237475058099661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503603237475058099661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P02AtanPositive.lo = N3.frac (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6653e8129cbae2ab
  have hBridge10 : q11EdgeS003G001082P02AtanPositive.hi = N3.frac (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ad8a91a60888e3
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1603821772224 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217476475535683848275986418151173304228107101334948495512366059146344520052982941136499045213902214291871221962726285489495976685075113058996110982098248548587535535676850176 rfl
  have hInt13 : (614515238983912400657008065482529093469374645828710148724907683574816729860100070258835950926617021651595730750203876614249085061317386234916228911937645626770524793163156151 : Int) * 1099511627776 < ((1603821772224 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 203808895700549610394711095830538706662174729990793942894133539927627899544298674076977815668441650733447894284490695649390284232380337026967270518654442651412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P02AtanPositive.lo) = N3.frac (1603821772224) 1099511627776 := root129_rdn_cert (1603821772224 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1603821772226 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250813239310646721743837974465470825857608596833470636905129082172940863196182065211123533016342237051789059332324471450870692737130184514024563197110385763696921888300204031 rfl
  have hInt17 : (614515238984325877080109445408011116815110451691387759115822120822918390287174099073386207955592579628300738252468471704210320530171907273226633423751069071858430384748950857 : Int) * 1099511627776 ≤ (1603821772226 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170472131925586736926859539516241185032673234492271801501370516901031556401099550002353327866001627973530056914892509688015568180325265571938818303642305436303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G001082P02AtanPositive.hi) = N3.frac (1603821772226) 1099511627776 := root129_rup_cert (1603821772226 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P02AtanValue.lo = N3.frac (25059715191) (17179869184) := rfl
  have hBridge20 : q11EdgeS003G001082P02AtanValue.hi = N3.frac (801910886113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603821772224 : Int) * 17179869184 = (25059715191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P02AtanPositive.lo) = q11EdgeS003G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603821772226 : Int) * 549755813888 = (801910886113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P02AtanPositive.hi) = q11EdgeS003G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P02 : EV := ⟨⟨((-202946608479 : Rat) / 549755813888), ((-202946608477 : Rat) / 549755813888)⟩, ⟨((175876757711 : Rat) / 274877906944), ((1407014061691 : Rat) / 2199023255552)⟩, ⟨((25059715191 : Rat) / 17179869184), ((801910886113 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G001082P02AtU_exact : edge q11EdgeS003G001082P02U q11EdgeS003G001082Y = q11EdgeS003G001082P02 := by
  refine q11Edge082_exact q11EdgeS003G001082P02U q11EdgeS003G001082Y q11EdgeS003G001082P02LogArgument q11EdgeS003G001082P02AtanArgument q11EdgeS003G001082P02LogValue q11EdgeS003G001082P02AtanValue q11EdgeS003G001082P02
    q11EdgeS003G001082P02LogArgument_exact q11EdgeS003G001082P02AtanArgument_exact q11EdgeS003G001082P02LogValue_exact q11EdgeS003G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P02U = N3.frac (9503603237475058099661) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (9503603237475058099661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503603237475058099661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P02LogValue.lo = N3.frac (175876757711) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G001082P02LogValue.hi = N3.frac (1407014061691) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (175876757711 : Int) * (274877906944 : Int) = (175876757711 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) = N3.frac (175876757711) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1407014061691 : Int) * (2199023255552 : Int) = (1407014061691 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) = N3.frac (1407014061691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P02AtanValue.lo = N3.frac (25059715191) (17179869184) := rfl
  have hBridge37 : q11EdgeS003G001082P02AtanValue.hi = N3.frac (801910886113) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((175876757711 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-99001149233 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-99001149233) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9503603237475058099661 : Int) * (-99001149233 : Int) * (1386394521872940397047662510080000 : Int) = (-940867642364490165039884047710013 : Int) * 5043673888841805445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-940867642364490165039884047710013) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135390090026654335649185792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (25059715191 : Int) * (135390090026654335649185792 : Int) = (41901307359157393623984375 : Int) * 1008734777768361089 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.lo) = N3.frac (41901307359157393623984375) (135390090026654335649185792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135390090026654335649185792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-940867642364490165039884047710013 : Int) * 135390090026654335649185792 + (41901307359157393623984375 : Int) * 1386394521872940397047662510080000) * (1386394521872940397047662510080000 : Int) = (-511798255006718454330284047710013 : Int) * 1386394521872940397047662510080000 * 135390090026654335649185792 := rfl
  have hBridge57 : ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.lo)) = N3.frac (-511798255006718454330284047710013) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1407014061691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-792009193861 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-792009193861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9503603237475058099661 : Int) * (-792009193861 : Int) * (11091156174983523176381300080640000 : Int) = (-7526941138887410510606647207381121 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7526941138887410510606647207381121) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (801910886113 : Int) * (4332482880852938740773945344 : Int) = (1340841835494708654370390625 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.hi) = N3.frac (1340841835494708654370390625) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (209267097641198550497760378880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7526941138887410510606647207381121 : Int) * 4332482880852938740773945344 + (1340841835494708654370390625 : Int) * 11091156174983523176381300080640000) * (209267097641198550497760378880000 : Int) = (-77252566792848233121102777497757 : Int) * 11091156174983523176381300080640000 * 4332482880852938740773945344 := rfl
  have hBridge77 : ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.hi)) = N3.frac (-77252566792848233121102777497757) (209267097641198550497760378880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386394521872940397047662510080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-405893216958 : Int) * 1386394521872940397047662510080000 ≤ (-511798255006718454330284047710013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602723551440212640581863092518912 rfl
  have hInt80 : (-511798255006718454330284047710013 : Int) * 1099511627776 < ((-405893216958 : Int)+1) * 1386394521872940397047662510080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783670970432727756465799417561087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.lo))) = N3.frac (-405893216958) 1099511627776 := root129_rdn_cert (-405893216958 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (209267097641198550497760378880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-405893216954 : Int)-1) * 209267097641198550497760378880000 < (-77252566792848233121102777497757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143447409109744883589296651501567 rfl
  have hInt84 : (-77252566792848233121102777497757 : Int) * 1099511627776 ≤ (-405893216954 : Int) * 209267097641198550497760378880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65819688531453666908463727378432 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.hi))) = N3.frac (-405893216954) 1099511627776 := root129_rup_cert (-405893216954 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P02.g.lo = N3.frac (-202946608479) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-405893216958 : Int) * 549755813888 = (-202946608479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.lo))) = q11EdgeS003G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P02.g.hi = N3.frac (-202946608477) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-405893216954 : Int) * 549755813888 = (-202946608477 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P02AtanValue.hi))) = q11EdgeS003G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P02.l.lo = N3.frac (175876757711) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (175876757711 : Int) * 274877906944 = (175876757711 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.lo) = q11EdgeS003G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P02.l.hi = N3.frac (1407014061691) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1407014061691 : Int) * 2199023255552 = (1407014061691 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P02LogValue.hi) = q11EdgeS003G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P02.a.lo = N3.frac (25059715191) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25059715191 : Int) * 17179869184 = (25059715191 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS003G001082P02AtanValue.lo = q11EdgeS003G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P02.a.hi = N3.frac (801910886113) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801910886113 : Int) * 549755813888 = (801910886113 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G001082P02AtanValue.hi = q11EdgeS003G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P02_exact : edge (q11EdgeS003G001082X - pinnedEdge 2) q11EdgeS003G001082Y = q11EdgeS003G001082P02 := by
  rw [q11EdgeS003G001082P02U_exact]
  exact q11EdgeS003G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
