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
def q11EdgeS003G001082P00U : Rat := ((10764521709685509460911 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082P00LogArgument : Rat := ((117020078840667203299495116054796489836949921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082P00AtanArgument : Rat := ((10764521709685509460911 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082P00U_exact : q11EdgeS003G001082X - pinnedEdge 0 = q11EdgeS003G001082P00U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (8 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (10764521709685509460911 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 0) = N3.frac (10764521709685509460911) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P00U = N3.frac (10764521709685509460911) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10764521709685509460911 : Int) * 5043673888841805445000 = (10764521709685509460911 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 0) = q11EdgeS003G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P00LogArgument_exact : q11EdgeS003G001082P00U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P00LogArgument := by
  have hBridge1 : q11EdgeS003G001082P00U = N3.frac (10764521709685509460911) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10764521709685509460911 : Int) * (10764521709685509460911 : Int) * (25438646296984620828154076727231648025000000 : Int) = (115874927638290643628872616054796489836949921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082P00U * q11EdgeS003G001082P00U) = N3.frac (115874927638290643628872616054796489836949921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00U ^ 2) = (q11EdgeS003G001082P00U * q11EdgeS003G001082P00U) := pow_two q11EdgeS003G001082P00U
  have hBridge8 : (q11EdgeS003G001082P00U ^ 2) = N3.frac (115874927638290643628872616054796489836949921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115874927638290643628872616054796489836949921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P00U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P00LogArgument = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 = (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P00U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P00AtanArgument_exact : q11EdgeS003G001082P00U / q11EdgeS003G001082Y = q11EdgeS003G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P00U = N3.frac (10764521709685509460911) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10764521709685509460911 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (10764521709685509460911 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P00U / q11EdgeS003G001082Y) = N3.frac (10764521709685509460911) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P00AtanArgument = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10764521709685509460911 : Int) * 1070117377850000000000 = (10764521709685509460911 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P00U / q11EdgeS003G001082Y) = q11EdgeS003G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P00LogK : Int := 2
def q11EdgeS003G001082P00LogDown : Rat := ((1264463288125 : Rat) / 1099511627776)
def q11EdgeS003G001082P00LogUp : Rat := ((632231644063 : Rat) / 549755813888)
def q11EdgeS003G001082P00LogY : Rat := ((164951660349 : Rat) / 2363974915901)
theorem q11EdgeS003G001082P00LogK_exact : logRed q11EdgeS003G001082P00LogArgument = q11EdgeS003G001082P00LogK := by
  have hBridge1 : q11EdgeS003G001082P00LogArgument = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1582650395857490132452689066167680106671519 : Int) * 117020078840667203299495116054796489836949921 + (7280335279570659608419160256801982677159296 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P00LogArgument.num = (117020078840667203299495116054796489836949921 : Int) ∧ q11EdgeS003G001082P00LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-1582650395857490132452689066167680106671519) (7280335279570659608419160256801982677159296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117020078840667203299495116054796489836949921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117020078840667203299495116054796489836949921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117020078840667203299495116054796489836949921 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117020078840667203299495116054796489836949921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P00LogArgument / pow2z (2 : Int)) = N3.frac (117020078840667203299495116054796489836949921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (117020078840667203299495116054796489836949921 : Int) * 3 ≤ (4 : Int) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55958104229752323351979879471316898889150237 rfl
  have hBridge42 : (q11EdgeS003G001082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101754585187938483312616306908926592100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101754585187938483312616306908926592099999999 rfl
  have hInt45 : (2 : Int) * 101754585187938483312616306908926592100000000 ≤ (117020078840667203299495116054796489836949921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147551066146124643273252734346536285310849763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117020078840667203299495116054796489836949921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G001082P00LogDown_exact : rdn (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK) = q11EdgeS003G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogArgument = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117020078840667203299495116054796489836949921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK) = N3.frac (117020078840667203299495116054796489836949921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264463288125 : Int) * 101754585187938483312616306908926592100000000 ≤ (117020078840667203299495116054796489836949921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41735946029135361815846192019199657204605696 rfl
  have hInt18 : (117020078840667203299495116054796489836949921 : Int) * 1099511627776 < ((1264463288125 : Int)+1) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60018639158803121496770114889726934895394303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK)) = N3.frac (1264463288125) 1099511627776 := root129_rdn_cert (1264463288125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P00LogDown = N3.frac (1264463288125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264463288125 : Int) * 1099511627776 = (1264463288125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK)) = q11EdgeS003G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P00LogUp_exact : rup (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK) = q11EdgeS003G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogArgument = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117020078840667203299495116054796489836949921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (117020078840667203299495116054796489836949921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK) = N3.frac (117020078840667203299495116054796489836949921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264463288126 : Int)-1) * 101754585187938483312616306908926592100000000 < (117020078840667203299495116054796489836949921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41735946029135361815846192019199657204605695 rfl
  have hInt18 : (117020078840667203299495116054796489836949921 : Int) * 1099511627776 ≤ (1264463288126 : Int) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60018639158803121496770114889726934895394304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK)) = N3.frac (1264463288126) 1099511627776 := root129_rup_cert (1264463288126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P00LogUp = N3.frac (632231644063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264463288126 : Int) * 549755813888 = (632231644063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P00LogArgument / pow2z q11EdgeS003G001082P00LogK)) = q11EdgeS003G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P00LogY_exact : logCoordinate q11EdgeS003G001082P00LogDown = q11EdgeS003G001082P00LogY := by
  have hBridge1 : q11EdgeS003G001082P00LogDown = N3.frac (1264463288125) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1264463288125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (164951660349 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P00LogDown - (1 : Rat)) = N3.frac (164951660349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1264463288125 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2363974915901 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P00LogDown + (1 : Rat)) = N3.frac (2363974915901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164951660349 : Int) * 1099511627776 * (2363974915901 : Int) = (164951660349 : Int) * 1099511627776 * (2363974915901 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P00LogDown - (1 : Rat)) / (q11EdgeS003G001082P00LogDown + (1 : Rat))) = N3.frac (164951660349) (2363974915901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P00LogDown = ((q11EdgeS003G001082P00LogDown - (1 : Rat)) / (q11EdgeS003G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P00LogDown = N3.frac (164951660349) (2363974915901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt23 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164951660349 : Int) * 2363974915901 = (164951660349 : Int) * 2363974915901 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P00LogDown = q11EdgeS003G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P00LogH0 : Rat := ((300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516 : Rat) / 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055)
def q11EdgeS003G001082P00LogH1 : Rat := ((53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983 : Rat) / 160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165)
def q11EdgeS003G001082P00LogH2 : Rat := ((1926474846931645624194416857707020196182334144126028945628417992683297462176 : Rat) / 9598864766097518973737018424896669522748937403028246752578333450401190497055)
def q11EdgeS003G001082P00LogH3 : Rat := ((344835674532453804402056780849098146117326784180071 : Rat) / 2404707073881664875476136189610981394889698744317277)
def q11EdgeS003G001082P00LogH4 : Rat := ((61717032885367566978276020 : Rat) / 553249362897904862241538299)
def q11EdgeS003G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P00LogP1 : Rat := ((27209050251891858801801 : Rat) / 5588377403009140022641801)
def q11EdgeS003G001082P00LogP2 : Rat := ((740332415609976424911795528726451915400843601 : Rat) / 31229961998463180200988781683259498634931152523601)
def q11EdgeS003G001082P00LogP3 : Rat := ((20143741899436337343470726306618835806438237028164231643612458125401 : Rat) / 174524813929045799522491244089030354959071589145968122774151517280021645401)
def q11EdgeS003G001082P00LogP4 : Rat := ((548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201 : Rat) / 975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201)
def q11EdgeS003G001082P00LogP5 : Rat := ((14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001 : Rat) / 5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001)
def q11EdgeS003G001082P00LogP6 : Rat := ((405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801 : Rat) / 30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801)
theorem q11EdgeS003G001082P00LogH6_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 6 0 = q11EdgeS003G001082P00LogH6 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P00LogH5_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 5 1 = q11EdgeS003G001082P00LogH5 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5588377403009140022641801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH6)) = q11EdgeS003G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 5 0 q11EdgeS003G001082P00LogH6 q11EdgeS003G001082P00LogH5 q11EdgeS003G001082P00LogH6_exact hBridge32
theorem q11EdgeS003G001082P00LogH4_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 4 2 = q11EdgeS003G001082P00LogH4 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH4 = N3.frac (61717032885367566978276020) (553249362897904862241538299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61472151433100540249059811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (1 : Int) * (61472151433100540249059811 : Int) = (27209050251891858801801 : Int) * 5588377403009140022641801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH5) = N3.frac (27209050251891858801801) (61472151433100540249059811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61472151433100540249059811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553249362897904862241538299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61472151433100540249059811 + (27209050251891858801801 : Int) * 9) * (553249362897904862241538299 : Int) = (61717032885367566978276020 : Int) * 9 * 61472151433100540249059811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH5)) = N3.frac (61717032885367566978276020) (553249362897904862241538299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553249362897904862241538299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553249362897904862241538299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61717032885367566978276020 : Int) * 553249362897904862241538299 = (61717032885367566978276020 : Int) * 553249362897904862241538299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH5)) = q11EdgeS003G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 4 1 q11EdgeS003G001082P00LogH5 q11EdgeS003G001082P00LogH4 q11EdgeS003G001082P00LogH5_exact hBridge32
theorem q11EdgeS003G001082P00LogH3_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 3 3 = q11EdgeS003G001082P00LogH3 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH3 = N3.frac (344835674532453804402056780849098146117326784180071) (2404707073881664875476136189610981394889698744317277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH4 = N3.frac (61717032885367566978276020) (553249362897904862241538299) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553249362897904862241538299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343529581983094982210876598515854484984242677759611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (61717032885367566978276020 : Int) * (343529581983094982210876598515854484984242677759611 : Int) = (186584649908403170168597476177665876154872345780 : Int) * 5588377403009140022641801 * 553249362897904862241538299 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH4) = N3.frac (186584649908403170168597476177665876154872345780) (343529581983094982210876598515854484984242677759611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343529581983094982210876598515854484984242677759611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2404707073881664875476136189610981394889698744317277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343529581983094982210876598515854484984242677759611 + (186584649908403170168597476177665876154872345780 : Int) * 7) * (2404707073881664875476136189610981394889698744317277 : Int) = (344835674532453804402056780849098146117326784180071 : Int) * 7 * 343529581983094982210876598515854484984242677759611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH4)) = N3.frac (344835674532453804402056780849098146117326784180071) (2404707073881664875476136189610981394889698744317277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2404707073881664875476136189610981394889698744317277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2404707073881664875476136189610981394889698744317277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344835674532453804402056780849098146117326784180071 : Int) * 2404707073881664875476136189610981394889698744317277 = (344835674532453804402056780849098146117326784180071 : Int) * 2404707073881664875476136189610981394889698744317277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH4)) = q11EdgeS003G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 3 2 q11EdgeS003G001082P00LogH4 q11EdgeS003G001082P00LogH3 q11EdgeS003G001082P00LogH4_exact hBridge32
theorem q11EdgeS003G001082P00LogH2_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 2 4 = q11EdgeS003G001082P00LogH2 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH2 = N3.frac (1926474846931645624194416857707020196182334144126028945628417992683297462176) (9598864766097518973737018424896669522748937403028246752578333450401190497055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH3 = N3.frac (344835674532453804402056780849098146117326784180071) (2404707073881664875476136189610981394889698744317277) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2404707073881664875476136189610981394889698744317277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919772953219503794747403684979333904549787480605649350515666690080238099411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (344835674532453804402056780849098146117326784180071 : Int) * (1919772953219503794747403684979333904549787480605649350515666690080238099411 : Int) = (1340378742428365889402634545537258326509332704075919022550260520611872553 : Int) * 5588377403009140022641801 * 2404707073881664875476136189610981394889698744317277 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH3) = N3.frac (1340378742428365889402634545537258326509332704075919022550260520611872553) (1919772953219503794747403684979333904549787480605649350515666690080238099411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919772953219503794747403684979333904549787480605649350515666690080238099411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9598864766097518973737018424896669522748937403028246752578333450401190497055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919772953219503794747403684979333904549787480605649350515666690080238099411 + (1340378742428365889402634545537258326509332704075919022550260520611872553 : Int) * 5) * (9598864766097518973737018424896669522748937403028246752578333450401190497055 : Int) = (1926474846931645624194416857707020196182334144126028945628417992683297462176 : Int) * 5 * 1919772953219503794747403684979333904549787480605649350515666690080238099411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH3)) = N3.frac (1926474846931645624194416857707020196182334144126028945628417992683297462176) (9598864766097518973737018424896669522748937403028246752578333450401190497055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9598864766097518973737018424896669522748937403028246752578333450401190497055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9598864766097518973737018424896669522748937403028246752578333450401190497055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1926474846931645624194416857707020196182334144126028945628417992683297462176 : Int) * 9598864766097518973737018424896669522748937403028246752578333450401190497055 = (1926474846931645624194416857707020196182334144126028945628417992683297462176 : Int) * 9598864766097518973737018424896669522748937403028246752578333450401190497055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH3)) = q11EdgeS003G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 2 3 q11EdgeS003G001082P00LogH3 q11EdgeS003G001082P00LogH2 q11EdgeS003G001082P00LogH3_exact hBridge32
theorem q11EdgeS003G001082P00LogH1_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 1 5 = q11EdgeS003G001082P00LogH1 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH1 = N3.frac (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983) (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH2 = N3.frac (1926474846931645624194416857707020196182334144126028945628417992683297462176) (9598864766097518973737018424896669522748937403028246752578333450401190497055) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9598864766097518973737018424896669522748937403028246752578333450401190497055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (1926474846931645624194416857707020196182334144126028945628417992683297462176 : Int) * (53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055 : Int) = (52417550919168822499514372022735006507985506630471482542987822954336795224657271065657951478178976 : Int) * 5588377403009140022641801 * 9598864766097518973737018424896669522748937403028246752578333450401190497055 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH2) = N3.frac (52417550919168822499514372022735006507985506630471482542987822954336795224657271065657951478178976) (53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055 + (52417550919168822499514372022735006507985506630471482542987822954336795224657271065657951478178976 : Int) * 3) * (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 : Int) = (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983 : Int) * 3 * 53642078953399989368493421413598728116370309294626320107526982457761960576552029824935208097410396055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH2)) = N3.frac (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983) (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983 : Int) * 160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 = (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983 : Int) * 160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH2)) = q11EdgeS003G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 1 4 q11EdgeS003G001082P00LogH2 q11EdgeS003G001082P00LogH1 q11EdgeS003G001082P00LogH2_exact hBridge32
theorem q11EdgeS003G001082P00LogH0_exact : hsum (q11EdgeS003G001082P00LogY ^ 2) 0 6 = q11EdgeS003G001082P00LogH0 := by
  have hBridge1 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt2 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge6 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge8 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P00LogH0 = N3.frac (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516) (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P00LogH1 = N3.frac (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983) (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165) := rfl
  have hInt19 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27209050251891858801801 : Int) * (53799331606157495835991964529666933135894265814517734555155945926624970962226001638132181951844932983 : Int) * (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) = (487942905730044417548596970129966534761098977958051176085293215303334649807814531552334718786925224893801489381523841567461 : Int) * 5588377403009140022641801 * 160926236860199968105480264240796184349110927883878960322580947373285881729656089474805624292231188165 := rfl
  have hBridge23 : ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH1) = N3.frac (487942905730044417548596970129966534761098977958051176085293215303334649807814531552334718786925224893801489381523841567461) (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 + (487942905730044417548596970129966534761098977958051176085293215303334649807814531552334718786925224893801489381523841567461 : Int) * 1) * (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) = (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516 : Int) * 1 * 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH1)) = N3.frac (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516) (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516 : Int) * 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 = (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516 : Int) * 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P00LogY ^ 2) * q11EdgeS003G001082P00LogH1)) = q11EdgeS003G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 0 5 q11EdgeS003G001082P00LogH1 q11EdgeS003G001082P00LogH0 q11EdgeS003G001082P00LogH1_exact hBridge32
theorem q11EdgeS003G001082P00LogP0_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P00LogP0 := by
  have hBridge1 : q11EdgeS003G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P00LogP1_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P00LogP1 := by
  have hBridge1 : q11EdgeS003G001082P00LogP1 = N3.frac (27209050251891858801801) (5588377403009140022641801) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27209050251891858801801 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 1 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP0 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27209050251891858801801 : Int) * 5588377403009140022641801 = (27209050251891858801801 : Int) * 5588377403009140022641801 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP0 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 0 q11EdgeS003G001082P00LogP0 q11EdgeS003G001082P00LogP1 q11EdgeS003G001082P00LogP0_exact hBridge19
theorem q11EdgeS003G001082P00LogP2_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P00LogP2 := by
  have hBridge1 : q11EdgeS003G001082P00LogP2 = N3.frac (740332415609976424911795528726451915400843601) (31229961998463180200988781683259498634931152523601) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP1 = N3.frac (27209050251891858801801) (5588377403009140022641801) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31229961998463180200988781683259498634931152523601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27209050251891858801801 : Int) * (27209050251891858801801 : Int) * (31229961998463180200988781683259498634931152523601 : Int) = (740332415609976424911795528726451915400843601 : Int) * 5588377403009140022641801 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP1 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (740332415609976424911795528726451915400843601) (31229961998463180200988781683259498634931152523601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31229961998463180200988781683259498634931152523601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31229961998463180200988781683259498634931152523601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740332415609976424911795528726451915400843601 : Int) * 31229961998463180200988781683259498634931152523601 = (740332415609976424911795528726451915400843601 : Int) * 31229961998463180200988781683259498634931152523601 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP1 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 1 q11EdgeS003G001082P00LogP1 q11EdgeS003G001082P00LogP2 q11EdgeS003G001082P00LogP1_exact hBridge19
theorem q11EdgeS003G001082P00LogP3_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P00LogP3 := by
  have hBridge1 : q11EdgeS003G001082P00LogP3 = N3.frac (20143741899436337343470726306618835806438237028164231643612458125401) (174524813929045799522491244089030354959071589145968122774151517280021645401) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP2 = N3.frac (740332415609976424911795528726451915400843601) (31229961998463180200988781683259498634931152523601) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (31229961998463180200988781683259498634931152523601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174524813929045799522491244089030354959071589145968122774151517280021645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740332415609976424911795528726451915400843601 : Int) * (27209050251891858801801 : Int) * (174524813929045799522491244089030354959071589145968122774151517280021645401 : Int) = (20143741899436337343470726306618835806438237028164231643612458125401 : Int) * 31229961998463180200988781683259498634931152523601 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP2 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (20143741899436337343470726306618835806438237028164231643612458125401) (174524813929045799522491244089030354959071589145968122774151517280021645401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174524813929045799522491244089030354959071589145968122774151517280021645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174524813929045799522491244089030354959071589145968122774151517280021645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20143741899436337343470726306618835806438237028164231643612458125401 : Int) * 174524813929045799522491244089030354959071589145968122774151517280021645401 = (20143741899436337343470726306618835806438237028164231643612458125401 : Int) * 174524813929045799522491244089030354959071589145968122774151517280021645401 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP2 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 2 q11EdgeS003G001082P00LogP2 q11EdgeS003G001082P00LogP3 q11EdgeS003G001082P00LogP2_exact hBridge19
theorem q11EdgeS003G001082P00LogP4_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P00LogP4 := by
  have hBridge1 : q11EdgeS003G001082P00LogP4 = N3.frac (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201) (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP3 = N3.frac (20143741899436337343470726306618835806438237028164231643612458125401) (174524813929045799522491244089030354959071589145968122774151517280021645401) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (174524813929045799522491244089030354959071589145968122774151517280021645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20143741899436337343470726306618835806438237028164231643612458125401 : Int) * (27209050251891858801801 : Int) * (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 : Int) = (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201 : Int) * 174524813929045799522491244089030354959071589145968122774151517280021645401 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP3 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201) (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201 : Int) * 975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 = (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201 : Int) * 975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP3 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 3 q11EdgeS003G001082P00LogP3 q11EdgeS003G001082P00LogP4 q11EdgeS003G001082P00LogP3_exact hBridge19
theorem q11EdgeS003G001082P00LogP5_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P00LogP5 := by
  have hBridge1 : q11EdgeS003G001082P00LogP5 = N3.frac (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001) (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP4 = N3.frac (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201) (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548092085602902864868102730484687370715036385665117042709305079027987084284567422462647201 : Int) * (27209050251891858801801 : Int) * (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 : Int) = (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001 : Int) * 975310526425454352154425843883613238479460168993205820136854226504762919573673269544276510862007201 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP4 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001) (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001 : Int) * 5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 = (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001 : Int) * 5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP4 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 4 q11EdgeS003G001082P00LogP4 q11EdgeS003G001082P00LogP5 q11EdgeS003G001082P00LogP4_exact hBridge19
theorem q11EdgeS003G001082P00LogP6_exact : (q11EdgeS003G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P00LogP6 := by
  have hBridge1 : q11EdgeS003G001082P00LogP6 = N3.frac (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801) (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801) := rfl
  have hBridge2 : q11EdgeS003G001082P00LogP5 = N3.frac (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001) (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001) := rfl
  have hBridge3 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hInt4 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge8 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge10 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge9.trans hBridge8
  have hInt11 : (5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14913065099833598432410485752536824574924740533279575120407404098715172182213031556318651761206632956362446409001 : Int) * (27209050251891858801801 : Int) * (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 : Int) = (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801 : Int) * 5450403306792957825882113257707460212187792739509733038342956161870848150828521788841033912134674788641827196729045505609001 * 5588377403009140022641801 := rfl
  have hBridge15 : (q11EdgeS003G001082P00LogP5 * (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801) (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801 : Int) * 30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 = (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801 : Int) * 30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 := rfl
  have hBridge19 : (q11EdgeS003G001082P00LogP5 * (q11EdgeS003G001082P00LogY ^ 2)) = q11EdgeS003G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00LogY ^ 2) 5 q11EdgeS003G001082P00LogP5 q11EdgeS003G001082P00LogP6 q11EdgeS003G001082P00LogP5_exact hBridge19
def q11EdgeS003G001082P00LogPositive : QI := ⟨((1677938316365 : Rat) / 1099511627776), ((1677938316367 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P00LogPositive_exact : logPos q11EdgeS003G001082P00LogArgument q11EdgeS003G001082P00LogK = q11EdgeS003G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P00LogArgument q11EdgeS003G001082P00LogK q11EdgeS003G001082P00LogDown q11EdgeS003G001082P00LogUp q11EdgeS003G001082P00LogY q11EdgeS003G001082P00LogH0 q11EdgeS003G001082P00LogP6 q11EdgeS003G001082P00LogPositive
    q11EdgeS003G001082P00LogDown_exact q11EdgeS003G001082P00LogUp_exact q11EdgeS003G001082P00LogY_exact q11EdgeS003G001082P00LogH0_exact q11EdgeS003G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00LogDown = N3.frac (1264463288125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P00LogUp = N3.frac (632231644063) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082P00LogY = N3.frac (164951660349) (2363974915901) := rfl
  have hBridge7 : q11EdgeS003G001082P00LogH0 = N3.frac (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516) (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055) := rfl
  have hBridge8 : q11EdgeS003G001082P00LogP6 = N3.frac (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801) (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1264463288125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1264463288124 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2363974915901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363974915900 rfl
  have hInt15 : (0 : Int) * 2363974915901 ≤ (164951660349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164951660349 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164951660349 : Int) * (300260124779342724841064826144040278205089699650993368284947882118199982945376512917809199886194038600194297309479026650062516 : Int) * (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) = (49528406118950499719447490209602467321061423499909081925790191700328214258063339178740474092814928509487845135199908942120231418848378084 : Int) * 2363974915901 * 299772181873612680423516229173910311670328600673035317108862588902896648295568698386256865167407113375300495820097502808495055 := rfl
  have hBridge21 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0) = N3.frac (49528406118950499719447490209602467321061423499909081925790191700328214258063339178740474092814928509487845135199908942120231418848378084) (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49528406118950499719447490209602467321061423499909081925790191700328214258063339178740474092814928509487845135199908942120231418848378084 : Int) * (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) = (99056812237900999438894980419204934642122846999818163851580383400656428516126678357480948185629857018975690270399817884240462837696756168 : Int) * 1 * 708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) = N3.frac (99056812237900999438894980419204934642122846999818163851580383400656428516126678357480948185629857018975690270399817884240462837696756168) (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72004100806021637598129879018085292507054914026047562459438221631230753725914759894331041711142067895016412270974363440902077905237940615633383197896745047086701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164951660349 : Int) * (405770337711107059856729637442505818294544853874662207524855973346237402164400633788930853107587083514476020554237717483055707041410801 : Int) * (72004100806021637598129879018085292507054914026047562459438221631230753725914759894331041711142067895016412270974363440902077905237940615633383197896745047086701 : Int) = (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 2363974915901 * 30458910676968058723322644947935748044502750164737084175451205576413325647140529613554475695157486598659409567204411482027466082452568527083384450801 := rfl
  have hBridge31 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) = N3.frac (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549) (72004100806021637598129879018085292507054914026047562459438221631230753725914759894331041711142067895016412270974363440902077905237940615633383197896745047086701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2363974915901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164951660349 : Int) * (164951660349 : Int) * (5588377403009140022641801 : Int) = (27209050251891858801801 : Int) * 2363974915901 * 2363974915901 := rfl
  have hBridge36 : (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) = N3.frac (27209050251891858801801) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082P00LogY ^ 2) = (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogY) := pow_two q11EdgeS003G001082P00LogY
  have hBridge38 : (q11EdgeS003G001082P00LogY ^ 2) = N3.frac (27209050251891858801801) (5588377403009140022641801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5588377403009140022641801 - (27209050251891858801801 : Int) * 1) * (5588377403009140022641801 : Int) = (5561168352757248163840000 : Int) * 1 * 5588377403009140022641801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2)) = N3.frac (5561168352757248163840000) (5588377403009140022641801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72004100806021637598129879018085292507054914026047562459438221631230753725914759894331041711142067895016412270974363440902077905237940615633383197896745047086701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5588377403009140022641801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71653522622787557704091991908709171948004454807399351487572726037030991052980893963457011048316271439694100075272182395861165265592866318978382848224751779840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5561168352757248163840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 5588377403009140022641801 * (71653522622787557704091991908709171948004454807399351487572726037030991052980893963457011048316271439694100075272182395861165265592866318978382848224751779840000 : Int) = (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 72004100806021637598129879018085292507054914026047562459438221631230753725914759894331041711142067895016412270974363440902077905237940615633383197896745047086701 * (5561168352757248163840000 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))) = N3.frac (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549) (71653522622787557704091991908709171948004454807399351487572726037030991052980893963457011048316271439694100075272182395861165265592866318978382848224751779840000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71653522622787557704091991908709171948004454807399351487572726037030991052980893963457011048316271439694100075272182395861165265592866318978382848224751779840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * (35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 : Int) = (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 1 * 71653522622787557704091991908709171948004454807399351487572726037030991052980893963457011048316271439694100075272182395861165265592866318978382848224751779840000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2)))) = N3.frac (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549) (35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((632231644063 : Int) * 1099511627776 - (1264463288125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264463288125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1264463288125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1264463288125 : Int) = (1 : Int) * 1099511627776 * (1264463288125 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) / q11EdgeS003G001082P00LogDown) = N3.frac (1) (1264463288125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((99056812237900999438894980419204934642122846999818163851580383400656428516126678357480948185629857018975690270399817884240462837696756168 : Int) * 35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 - (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555) * (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) = (55087160934242455959774485566838582077426440586733863038843546403936817177615034009065225085152886685550891944386983697122408823244504142876346018630851804186961 : Int) * 708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 * 35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) = N3.frac (55087160934242455959774485566838582077426440586733863038843546403936817177615034009065225085152886685550891944386983697122408823244504142876346018630851804186961) (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((55087160934242455959774485566838582077426440586733863038843546403936817177615034009065225085152886685550891944386983697122408823244504142876346018630851804186961 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) * (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Int) = (458845497092552522119462724953018050927855662974690646928208649127165250267359725217576581080889942866650632020763165592866073406812560916247508054445423863725467371311823189 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogK : Rat) * L2.lo)) = N3.frac (458845497092552522119462724953018050927855662974690646928208649127165250267359725217576581080889942866650632020763165592866073406812560916247508054445423863725467371311823189) (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((99056812237900999438894980419204934642122846999818163851580383400656428516126678357480948185629857018975690270399817884240462837696756168 : Int) * 35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 + (66932490925821557822263279757338132754778073175879117072746594490552348938942330803912055037649515754819345767167762706870024150540842124332029549 : Int) * 708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555) * (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) = (55087160934243928474574853641110671869581102025654468156453415744512417602693826160741881816430572750761720233733589722729286514024055283407657917157587108837039 : Int) * 708653918434132812815228966924103271734181752613073675760826305063490240009811788758619607248305127127605161856918596227332208951999369555 * 35826761311393778852045995954354585974002227403699675743786363018515495526490446981728505524158135719847050037636091197930582632796433159489191424112375889920000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) = N3.frac (55087160934243928474574853641110671869581102025654468156453415744512417602693826160741881816430572750761720233733589722729286514024055283407657917157587108837039) (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264463288125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((55087160934243928474574853641110671869581102025654468156453415744512417602693826160741881816430572750761720233733589722729286514024055283407657917157587108837039 : Int) * 1264463288125 + (1 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) * (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) = (55087160934555597763929795281933650235399049086515899128131430616006178309067889242670312649258326391848269745151669629440454719042230855250348551505244639540911 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 * 1264463288125 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) / q11EdgeS003G001082P00LogDown)) = N3.frac (55087160934555597763929795281933650235399049086515899128131430616006178309067889242670312649258326391848269745151669629440454719042230855250348551505244639540911) (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((55087160934555597763929795281933650235399049086515899128131430616006178309067889242670312649258326391848269745151669629440454719042230855250348551505244639540911 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000) * (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Int) = (458845497092791430356876893092625084689999843585940827730146464385153801596259990125422977310205303538567902621880234774807816110537018251703192983946701302738156741528553131 : Int) * 394094374425331567372505955497900445714024501440696433181649993203670450791394916799013560765739492918317550413997003177236408960760764754381105665236134789120000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) / q11EdgeS003G001082P00LogDown)) + ((q11EdgeS003G001082P00LogK : Rat) * L2.hi)) = N3.frac (458845497092791430356876893092625084689999843585940827730146464385153801596259990125422977310205303538567902621880234774807816110537018251703192983946701302738156741528553131) (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1677938316365 : Int) * 300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 ≤ (458845497092552522119462724953018050927855662974690646928208649127165250267359725217576581080889942866650632020763165592866073406812560916247508054445423863725467371311823189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281593047780184637903990419704447706291299670378371767294277594828637375889496280841858795556372185987494659731873205963851765019477133969435541807872789017438519011693297664 rfl
  have hInt114 : (458845497092552522119462724953018050927855662974690646928208649127165250267359725217576581080889942866650632020763165592866073406812560916247508054445423863725467371311823189 : Int) * 1099511627776 < ((1677938316365 : Int)+1) * 300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19077098723516814253988367143926046847451932893643944056468554771330924580012780436685486033700058975821342476071284985577868281884533476228753896195306982561480988306702335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogK : Rat) * L2.lo))) = N3.frac (1677938316365) 1099511627776 := root129_rdn_cert (1677938316365 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1677938316367 : Int)-1) * 300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 < (458845497092791430356876893092625084689999843585940827730146464385153801596259990125422977310205303538567902621880234774807816110537018251703192983946701302738156741528553131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243605286284830262010298941650211185033973019019308365383692904439927296203788972233315296386591230465477397699098939588671514407259282072712606944031348783887551447911366655 rfl
  have hInt118 : (458845497092791430356876893092625084689999843585940827730146464385153801596259990125422977310205303538567902621880234774807816110537018251703192983946701302738156741528553131 : Int) * 1099511627776 ≤ (1677938316367 : Int) * 300670146503701452157978786848373753138751603272015711350746149599968300469509061278544281590072244963316002207944490949429633301361667445664295704068096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57064860218871190147679845198162568104778584252707345967053245160041004265720089045228985203481014497838604508845551360758118894102385372951688760036747216112448552088633344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) / q11EdgeS003G001082P00LogDown)) + ((q11EdgeS003G001082P00LogK : Rat) * L2.hi))) = N3.frac (1677938316367) 1099511627776 := root129_rup_cert (1677938316367 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082P00LogPositive.lo = N3.frac (1677938316365) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G001082P00LogPositive.hi = N3.frac (1677938316367) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1677938316365 : Int) * 1099511627776 = (1677938316365 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogK : Rat) * L2.lo))) = q11EdgeS003G001082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1677938316367 : Int) * 1099511627776 = (1677938316367 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P00LogY * q11EdgeS003G001082P00LogP6) / ((1 : Rat) - (q11EdgeS003G001082P00LogY ^ 2))))) + ((q11EdgeS003G001082P00LogUp - q11EdgeS003G001082P00LogDown) / q11EdgeS003G001082P00LogDown)) + ((q11EdgeS003G001082P00LogK : Rat) * L2.hi))) = q11EdgeS003G001082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082P00LogValue : QI := ⟨((1677938316365 : Rat) / 1099511627776), ((1677938316367 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P00LogValue_exact : logI q11EdgeS003G001082P00LogArgument = q11EdgeS003G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P00LogArgument q11EdgeS003G001082P00LogK q11EdgeS003G001082P00LogPositive q11EdgeS003G001082P00LogValue q11EdgeS003G001082P00LogK_exact q11EdgeS003G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00LogArgument = N3.frac (117020078840667203299495116054796489836949921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (117020078840667203299495116054796489836949921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117020078840667203299495116054796489836949920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P00LogPositive.lo = N3.frac (1677938316365) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G001082P00LogPositive.hi = N3.frac (1677938316367) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082P00LogValue.lo = N3.frac (1677938316365) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G001082P00LogValue.hi = N3.frac (1677938316367) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1677938316365 : Int) * 1099511627776 = (1677938316365 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G001082P00LogPositive.lo = q11EdgeS003G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1677938316367 : Int) * 1099511627776 = (1677938316367 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082P00LogPositive.hi = q11EdgeS003G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P00AtanMagnitude : Rat := ((10764521709685509460911 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082P00AtanReduced : Rat := ((1070117377850000000000 : Rat) / 10764521709685509460911)
def q11EdgeS003G001082P00AtanRatio : Rat := ((1070117377850000000000 : Rat) / 10764521709685509460911)
def q11EdgeS003G001082P00AtanDown : Rat := ((109304113249 : Rat) / 1099511627776)
def q11EdgeS003G001082P00AtanUp : Rat := ((54652056625 : Rat) / 549755813888)
def q11EdgeS003G001082P00AtanIndex : Nat := 0
theorem q11EdgeS003G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P00AtanArgument = q11EdgeS003G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P00AtanArgument = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (10764521709685509460911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764521709685509460911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P00AtanMagnitude = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764521709685509460911 : Int) * 1070117377850000000000 = (10764521709685509460911 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P00AtanArgument = q11EdgeS003G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P00AtanMagnitude = q11EdgeS003G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P00AtanMagnitude = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (10764521709685509460911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9694404331835509460910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (10764521709685509460911 : Int) = (1070117377850000000000 : Int) * 1 * (10764521709685509460911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P00AtanMagnitude) = N3.frac (1070117377850000000000) (10764521709685509460911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P00AtanReduced = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hInt14 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 10764521709685509460911 = (1070117377850000000000 : Int) * 10764521709685509460911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P00AtanMagnitude) = q11EdgeS003G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P00AtanIndex_exact : atIdx q11EdgeS003G001082P00AtanReduced = q11EdgeS003G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P00AtanReduced = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10764521709685509460911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10764521709685509460910 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 10764521709685509460911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2203582686885509460910 rfl
  have hBridge13 : q11EdgeS003G001082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082P00AtanIndex]
theorem q11EdgeS003G001082P00AtanRatio_exact : (q11EdgeS003G001082P00AtanReduced - (q11EdgeS003G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P00AtanReduced * ((q11EdgeS003G001082P00AtanIndex : Rat) / 4)) = q11EdgeS003G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P00AtanReduced = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 10764521709685509460911) * (10764521709685509460911 : Int) = (1070117377850000000000 : Int) * 10764521709685509460911 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082P00AtanReduced - ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (10764521709685509460911) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10764521709685509460911 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082P00AtanReduced * ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P00AtanReduced * ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (10764521709685509460911 : Int) = (1070117377850000000000 : Int) * 10764521709685509460911 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P00AtanReduced - ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P00AtanReduced * ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (10764521709685509460911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P00AtanRatio = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hInt35 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10764521709685509460911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 10764521709685509460911 = (1070117377850000000000 : Int) * 10764521709685509460911 := rfl
  have hBridge38 : ((q11EdgeS003G001082P00AtanReduced - ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P00AtanReduced * ((q11EdgeS003G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P00AtanDown_exact : rdn q11EdgeS003G001082P00AtanRatio = q11EdgeS003G001082P00AtanDown := by
  have hBridge1 : q11EdgeS003G001082P00AtanRatio = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hInt2 : 0 < (10764521709685509460911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109304113249 : Int) * 10764521709685509460911 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4454320871923117290161 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((109304113249 : Int)+1) * 10764521709685509460911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6310200837762392170749 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P00AtanRatio) = N3.frac (109304113249) 1099511627776 := root129_rdn_cert (109304113249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109304113249 : Int) * 1099511627776 = (109304113249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P00AtanRatio) = q11EdgeS003G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P00AtanUp_exact : rup q11EdgeS003G001082P00AtanRatio = q11EdgeS003G001082P00AtanUp := by
  have hBridge1 : q11EdgeS003G001082P00AtanRatio = N3.frac (1070117377850000000000) (10764521709685509460911) := rfl
  have hInt2 : 0 < (10764521709685509460911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109304113250 : Int)-1) * 10764521709685509460911 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4454320871923117290160 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (109304113250 : Int) * 10764521709685509460911 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6310200837762392170750 rfl
  have hBridge5 : (rup q11EdgeS003G001082P00AtanRatio) = N3.frac (109304113250) 1099511627776 := root129_rup_cert (109304113250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P00AtanUp = N3.frac (54652056625) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109304113250 : Int) * 549755813888 = (54652056625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P00AtanRatio) = q11EdgeS003G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P00AtanH0 : Rat := ((8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G001082P00AtanH1 : Rat := ((2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G001082P00AtanH2 : Rat := ((1215847656372174161488824848915214365380853577980467571458804761527182489093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G001082P00AtanH3 : Rat := ((143585504664439606305022850771828577635149732243135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G001082P00AtanH4 : Rat := ((13190657513202568965743927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P00AtanP1 : Rat := ((11947389173150217336001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082P00AtanP2 : Rat := ((142740108054707033876493066282381237330672001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082P00AtanP3 : Rat := ((1705371621547098946995430452309136204016101311836124853317340008001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082P00AtanP4 : Rat := ((20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082P00AtanP5 : Rat := ((243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082P00AtanP6 : Rat := ((2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082P00AtanH6_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 6 0 = q11EdgeS003G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P00AtanH5_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 5 1 = q11EdgeS003G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11947389173150217336001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH6)) = q11EdgeS003G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 5 0 q11EdgeS003G001082P00AtanH6 q11EdgeS003G001082P00AtanH5 q11EdgeS003G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a0b9f796ed4e80f : q11EdgeS003G001082P00AtanH4 = N3.frac (13190657513202568965743927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanH4_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 4 2 = q11EdgeS003G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH4 = N3.frac (13190657513202568965743927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a0b9f796ed4e80f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11947389173150217336001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11947389173150217336001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH5) = N3.frac (-11947389173150217336001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11947389173150217336001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190657513202568965743927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH5)) = N3.frac (13190657513202568965743927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190657513202568965743927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190657513202568965743927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH5)) = q11EdgeS003G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 4 1 q11EdgeS003G001082P00AtanH5 q11EdgeS003G001082P00AtanH4 q11EdgeS003G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6c426ff1583c261 : q11EdgeS003G001082P00AtanH3 = N3.frac (143585504664439606305022850771828577635149732243135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanH3_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 3 3 = q11EdgeS003G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH3 = N3.frac (143585504664439606305022850771828577635149732243135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6c426ff1583c261
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH4 = N3.frac (13190657513202568965743927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a0b9f796ed4e80f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11947389173150217336001 : Int) * (13190657513202568965743927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-157593918759968942448849666726205901541084215927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH4) = N3.frac (-157593918759968942448849666726205901541084215927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-157593918759968942448849666726205901541084215927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143585504664439606305022850771828577635149732243135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH4)) = N3.frac (143585504664439606305022850771828577635149732243135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143585504664439606305022850771828577635149732243135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143585504664439606305022850771828577635149732243135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH4)) = q11EdgeS003G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 3 2 q11EdgeS003G001082P00AtanH4 q11EdgeS003G001082P00AtanH3 q11EdgeS003G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de7f09672664e545 : q11EdgeS003G001082P00AtanH2 = N3.frac (1215847656372174161488824848915214365380853577980467571458804761527182489093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanH2_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 2 4 = q11EdgeS003G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH2 = N3.frac (1215847656372174161488824848915214365380853577980467571458804761527182489093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de7f09672664e545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH3 = N3.frac (143585504664439606305022850771828577635149732243135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6c426ff1583c261
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11947389173150217336001 : Int) * (143585504664439606305022850771828577635149732243135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1715471903849235782480063819925633217518552510867273303893667193720603135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH3) = N3.frac (-1715471903849235782480063819925633217518552510867273303893667193720603135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1715471903849235782480063819925633217518552510867273303893667193720603135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215847656372174161488824848915214365380853577980467571458804761527182489093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH3)) = N3.frac (1215847656372174161488824848915214365380853577980467571458804761527182489093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215847656372174161488824848915214365380853577980467571458804761527182489093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215847656372174161488824848915214365380853577980467571458804761527182489093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH3)) = q11EdgeS003G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 2 3 q11EdgeS003G001082P00AtanH3 q11EdgeS003G001082P00AtanH2 q11EdgeS003G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c14f2822e399efb4 : q11EdgeS003G001082P00AtanH1 = N3.frac (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanH1_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 1 5 = q11EdgeS003G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH1 = N3.frac (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c14f2822e399efb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH2 = N3.frac (1215847656372174161488824848915214365380853577980467571458804761527182489093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de7f09672664e545
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11947389173150217336001 : Int) * (1215847656372174161488824848915214365380853577980467571458804761527182489093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14526205125940979431365226835146250140661410875747507132980202775587618767977086239947926698737093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH2) = N3.frac (-14526205125940979431365226835146250140661410875747507132980202775587618767977086239947926698737093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14526205125940979431365226835146250140661410875747507132980202775587618767977086239947926698737093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH2)) = N3.frac (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH2)) = q11EdgeS003G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 1 4 q11EdgeS003G001082P00AtanH2 q11EdgeS003G001082P00AtanH1 q11EdgeS003G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5062dca67190d6e : q11EdgeS003G001082P00AtanH0 = N3.frac (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanH0_exact : hsum (-q11EdgeS003G001082P00AtanDown ^ 2) 0 6 = q11EdgeS003G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge8 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (-11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P00AtanH0 = N3.frac (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5062dca67190d6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P00AtanH1 = N3.frac (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c14f2822e399efb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11947389173150217336001 : Int) * (2452538821362710165734884843790686442225462312446186442155852854259076164508662749036573283713008187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29301435761079438388222137520764819071749126400445328590538518402568450003850114720655819974101070520621336202681042840187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH1) = N3.frac (-29301435761079438388222137520764819071749126400445328590538518402568450003850114720655819974101070520621336202681042840187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29301435761079438388222137520764819071749126400445328590538518402568450003850114720655819974101070520621336202681042840187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH1)) = N3.frac (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P00AtanDown ^ 2)) * q11EdgeS003G001082P00AtanH1)) = q11EdgeS003G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P00AtanDown ^ 2) 0 5 q11EdgeS003G001082P00AtanH1 q11EdgeS003G001082P00AtanH0 q11EdgeS003G001082P00AtanH1_exact hBridge33
theorem q11EdgeS003G001082P00AtanP0_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14941c032bc6de85 : q11EdgeS003G001082P00AtanP1 = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP1_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP1 = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14941c032bc6de85
  have hBridge2 : q11EdgeS003G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP0 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11947389173150217336001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11947389173150217336001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP0 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 0 q11EdgeS003G001082P00AtanP0 q11EdgeS003G001082P00AtanP1 q11EdgeS003G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5bb1159d5c3f84d3 : q11EdgeS003G001082P00AtanP2 = N3.frac (142740108054707033876493066282381237330672001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP2_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP2 = N3.frac (142740108054707033876493066282381237330672001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bb1159d5c3f84d3
  have hBridge2 : q11EdgeS003G001082P00AtanP1 = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14941c032bc6de85
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11947389173150217336001 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142740108054707033876493066282381237330672001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP1 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (142740108054707033876493066282381237330672001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142740108054707033876493066282381237330672001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142740108054707033876493066282381237330672001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP1 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 1 q11EdgeS003G001082P00AtanP1 q11EdgeS003G001082P00AtanP2 q11EdgeS003G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ce17e9fc9a265e4 : q11EdgeS003G001082P00AtanP3 = N3.frac (1705371621547098946995430452309136204016101311836124853317340008001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP3_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP3 = N3.frac (1705371621547098946995430452309136204016101311836124853317340008001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ce17e9fc9a265e4
  have hBridge2 : q11EdgeS003G001082P00AtanP2 = N3.frac (142740108054707033876493066282381237330672001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bb1159d5c3f84d3
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142740108054707033876493066282381237330672001 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1705371621547098946995430452309136204016101311836124853317340008001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP2 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (1705371621547098946995430452309136204016101311836124853317340008001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1705371621547098946995430452309136204016101311836124853317340008001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1705371621547098946995430452309136204016101311836124853317340008001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP2 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 2 q11EdgeS003G001082P00AtanP2 q11EdgeS003G001082P00AtanP3 q11EdgeS003G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd108b75c4b14cc3 : q11EdgeS003G001082P00AtanP4 = N3.frac (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP4_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP4 = N3.frac (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd108b75c4b14cc3
  have hBridge2 : q11EdgeS003G001082P00AtanP3 = N3.frac (1705371621547098946995430452309136204016101311836124853317340008001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ce17e9fc9a265e4
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1705371621547098946995430452309136204016101311836124853317340008001 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP3 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP3 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 3 q11EdgeS003G001082P00AtanP3 q11EdgeS003G001082P00AtanP4 q11EdgeS003G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e242f1aab825d03 : q11EdgeS003G001082P00AtanP5 = N3.frac (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP5_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP5 = N3.frac (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e242f1aab825d03
  have hBridge2 : q11EdgeS003G001082P00AtanP4 = N3.frac (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd108b75c4b14cc3
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20374738447469439850773417440360272598510436850182775199173945190091438476634446245344001 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP4 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP4 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 4 q11EdgeS003G001082P00AtanP4 q11EdgeS003G001082P00AtanP5 q11EdgeS003G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8412edae560bb994 : q11EdgeS003G001082P00AtanP6 = N3.frac (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanP6_exact : (q11EdgeS003G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P00AtanP6 = N3.frac (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8412edae560bb994
  have hBridge2 : q11EdgeS003G001082P00AtanP5 = N3.frac (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e242f1aab825d03
  have hBridge3 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109304113249 : Int) * (109304113249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11947389173150217336001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P00AtanDown ^ 2) = (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanDown) := pow_two q11EdgeS003G001082P00AtanDown
  have hBridge10 : (q11EdgeS003G001082P00AtanDown ^ 2) = N3.frac (11947389173150217336001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243424929533063853852801073137412583810129801598796307150132909348150841158002719980031435407188585680046680001 : Int) * (11947389173150217336001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P00AtanP5 * (q11EdgeS003G001082P00AtanDown ^ 2)) = N3.frac (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P00AtanP5 * (q11EdgeS003G001082P00AtanDown ^ 2)) = q11EdgeS003G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P00AtanDown ^ 2) 5 q11EdgeS003G001082P00AtanP5 q11EdgeS003G001082P00AtanP6 q11EdgeS003G001082P00AtanP5_exact hBridge19
def q11EdgeS003G001082P00AtanSeries : QI := ⟨((15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Rat) / (45045 * 2 ^ 520)), ((15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G001082P00AtanShifted : QI := ⟨((15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Rat) / (45045 * 2 ^ 520)), ((15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G001082P00AtanPositive : QI := ⟨((4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G001082P00AtanValue : QI := ⟨((809081332097 : Rat) / 549755813888), ((404540666049 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f6a96f2e1f3873b7 : q11EdgeS003G001082P00AtanSeries.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e66fd025ca290f9c : q11EdgeS003G001082P00AtanSeries.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanSeries_exact : atser q11EdgeS003G001082P00AtanRatio = q11EdgeS003G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P00AtanRatio q11EdgeS003G001082P00AtanDown q11EdgeS003G001082P00AtanUp q11EdgeS003G001082P00AtanH0 q11EdgeS003G001082P00AtanP6 q11EdgeS003G001082P00AtanSeries
    q11EdgeS003G001082P00AtanDown_exact q11EdgeS003G001082P00AtanUp_exact q11EdgeS003G001082P00AtanH0_exact q11EdgeS003G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00AtanDown = N3.frac (109304113249) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P00AtanUp = N3.frac (54652056625) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082P00AtanH0 = N3.frac (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5062dca67190d6e
  have hBridge7 : q11EdgeS003G001082P00AtanP6 = N3.frac (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8412edae560bb994
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109304113249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109304113249 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109304113249 : Int) * (8918194391810058824769537793469671325480681445752814143367696152010775560284504624671065329141576515404783154682889021707653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (974795329779003347879961405302794527207148344108258647187111582447607330909658920154910364109968339394203211015745986311232122881994597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) = N3.frac (974795329779003347879961405302794527207148344108258647187111582447607330909658920154910364109968339394203211015745986311232122881994597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109304113249 : Int) * (2908292367578181677469297877897898422245595960692068931072070258525417361217323327788240822100806053066076522804414578384074744016001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) = N3.frac (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat)) = N3.frac (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((974795329779003347879961405302794527207148344108258647187111582447607330909658920154910364109968339394203211015745986311232122881994597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) - ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat))) = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((974795329779003347879961405302794527207148344108258647187111582447607330909658920154910364109968339394203211015745986311232122881994597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (317888318306967905935600926966267263204231041778982854858015942518746926995489049521215423509391366918519131928713862152839493238005658372097249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15319918159125828168080294428202266848028993636791450428685311667628810507096501495826445921975652348974571960190212834148985616170334524858586373659807145871721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) + ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat))) = N3.frac (15319918159125828168080294428202266848028993636791450428685311667628810507096501495826445921975652348974571960190212834148985616170334524858586373659807145871721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54652056625 : Int) * 1099511627776 - (109304113249 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082P00AtanUp - q11EdgeS003G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15319918159125828168080294428202266848028993636791450428685311667628810507096501495826445921975652348974571960190212834148985616170334524858586373659807145871721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) + ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P00AtanUp - q11EdgeS003G001082P00AtanDown)) = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082P00AtanSeries.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6a96f2e1f3873b7
  have hBridge52 : q11EdgeS003G001082P00AtanSeries.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66fd025ca290f9c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) - ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat))) = q11EdgeS003G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanH0) + ((q11EdgeS003G001082P00AtanDown * q11EdgeS003G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P00AtanUp - q11EdgeS003G001082P00AtanDown)) = q11EdgeS003G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bb1e2e5e9546d743 : q11EdgeS003G001082P00AtanShifted.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3aeb1797517a4419 : q11EdgeS003G001082P00AtanShifted.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanShifted_exact : atanS q11EdgeS003G001082P00AtanReduced = q11EdgeS003G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P00AtanReduced q11EdgeS003G001082P00AtanRatio q11EdgeS003G001082P00AtanIndex q11EdgeS003G001082P00AtanSeries q11EdgeS003G001082P00AtanShifted
    q11EdgeS003G001082P00AtanIndex_exact q11EdgeS003G001082P00AtanRatio_exact q11EdgeS003G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00AtanSeries.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6a96f2e1f3873b7
  have hBridge5 : q11EdgeS003G001082P00AtanSeries.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66fd025ca290f9c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082P00AtanSeries.lo) = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082P00AtanSeries.hi) = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082P00AtanShifted.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1e2e5e9546d743
  have hBridge17 : q11EdgeS003G001082P00AtanShifted.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aeb1797517a4419
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082P00AtanSeries.lo) = q11EdgeS003G001082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082P00AtanSeries.hi) = q11EdgeS003G001082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ced2bf3fee222c0d : q11EdgeS003G001082P00AtanPositive.lo = N3.frac (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6745c349386ec7b : q11EdgeS003G001082P00AtanPositive.hi = N3.frac (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P00AtanPositive_exact : atanP q11EdgeS003G001082P00AtanMagnitude = q11EdgeS003G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P00AtanMagnitude q11EdgeS003G001082P00AtanReduced q11EdgeS003G001082P00AtanShifted q11EdgeS003G001082P00AtanPositive
    q11EdgeS003G001082P00AtanReduced_exact q11EdgeS003G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00AtanMagnitude = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (10764521709685509460911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9694404331835509460910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P00AtanShifted.lo = N3.frac (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1e2e5e9546d743
  have hBridge24 : q11EdgeS003G001082P00AtanShifted.hi = N3.frac (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aeb1797517a4419
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15319918159266447331529278298264850895245026813033896032021655293119261232342826365801582264333971537387066956031107238261349377498659978923059914471428986849641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P00AtanShifted.hi) = N3.frac (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15319918159123625202034427140614133133605117404657445107565783316444644456614846579622367182862470326089651878017467496564719629105615347170446994447288511936151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P00AtanShifted.lo) = N3.frac (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P00AtanPositive.lo = N3.frac (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ced2bf3fee222c0d
  have hBridge46 : q11EdgeS003G001082P00AtanPositive.hi = N3.frac (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6745c349386ec7b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P00AtanShifted.hi) = q11EdgeS003G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P00AtanShifted.lo) = q11EdgeS003G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P00AtanValue_exact : atanI q11EdgeS003G001082P00AtanArgument = q11EdgeS003G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P00AtanArgument q11EdgeS003G001082P00AtanMagnitude q11EdgeS003G001082P00AtanPositive q11EdgeS003G001082P00AtanValue
    q11EdgeS003G001082P00AtanMagnitude_exact q11EdgeS003G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00AtanArgument = N3.frac (10764521709685509460911) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (10764521709685509460911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764521709685509460911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P00AtanPositive.lo = N3.frac (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ced2bf3fee222c0d
  have hBridge10 : q11EdgeS003G001082P00AtanPositive.hi = N3.frac (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6745c349386ec7b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1618162664194 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339905857199440908448096326141745281030550481933888832433864040538461618838967134188330785035646814766278830033010480950485546347428760173106613575848966080112748749737951232 rfl
  have hInt13 : (4340070346133336886537629646702976791925188877296084255058588735897281662336749092770683930164710984370000256327517334460862268844611748462923670455761956212088535917864749307 : Int) * 1099511627776 < ((1618162664194 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2609091741454193302246786271730238795201422337346308236411633152979345318342004172306007241140760240410954983697508387021718280074759390428637056929419872319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P00AtanPositive.lo) = N3.frac (1618162664194) 1099511627776 := root129_rdn_cert (1618162664194 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1618162664196 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 386105419901953397464256765952410727050689980521340575372412830577380108575146398782983531088901032897632224913651307556940973283790821673604653887645017785878453218101428223 rfl
  have hInt17 : (4340070346136061002486648376564277757199395204965475969500567691345661269654547970533988584538106327262972569742045757632268261910629238275361077375198574358314150327519999749 : Int) * 1099511627776 ≤ (1618162664196 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2562892178751680813230625831919573349181282838758856493473084362940426828605824907711354495087506022279601588816867560415262853138397328928139016617623820614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G001082P00AtanPositive.hi) = N3.frac (1618162664196) 1099511627776 := root129_rup_cert (1618162664196 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P00AtanValue.lo = N3.frac (809081332097) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082P00AtanValue.hi = N3.frac (404540666049) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618162664194 : Int) * 549755813888 = (809081332097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P00AtanPositive.lo) = q11EdgeS003G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618162664196 : Int) * 274877906944 = (404540666049 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P00AtanPositive.hi) = q11EdgeS003G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P00 : EV := ⟨⟨((-106369990085 : Rat) / 549755813888), ((-106369990083 : Rat) / 549755813888)⟩, ⟨((1677938316365 : Rat) / 2199023255552), ((1677938316367 : Rat) / 2199023255552)⟩, ⟨((809081332097 : Rat) / 549755813888), ((404540666049 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G001082P00AtU_exact : edge q11EdgeS003G001082P00U q11EdgeS003G001082Y = q11EdgeS003G001082P00 := by
  refine q11Edge082_exact q11EdgeS003G001082P00U q11EdgeS003G001082Y q11EdgeS003G001082P00LogArgument q11EdgeS003G001082P00AtanArgument q11EdgeS003G001082P00LogValue q11EdgeS003G001082P00AtanValue q11EdgeS003G001082P00
    q11EdgeS003G001082P00LogArgument_exact q11EdgeS003G001082P00AtanArgument_exact q11EdgeS003G001082P00LogValue_exact q11EdgeS003G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P00U = N3.frac (10764521709685509460911) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (10764521709685509460911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764521709685509460911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P00LogValue.lo = N3.frac (1677938316365) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G001082P00LogValue.hi = N3.frac (1677938316367) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1677938316365 : Int) * (2199023255552 : Int) = (1677938316365 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) = N3.frac (1677938316365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1677938316367 : Int) * (2199023255552 : Int) = (1677938316367 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) = N3.frac (1677938316367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P00AtanValue.lo = N3.frac (809081332097) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082P00AtanValue.hi = N3.frac (404540666049) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1677938316365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-521084939187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-521084939187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10764521709685509460911 : Int) * (-521084939187 : Int) * (11091156174983523176381300080640000 : Int) = (-5609230140468614966333921588619357 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5609230140468614966333921588619357) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (809081332097 : Int) * (4332482880852938740773945344 : Int) = (1352831239954729190392890625 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.lo) = N3.frac (1352831239954729190392890625) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5609230140468614966333921588619357 : Int) * 4332482880852938740773945344 + (1352831239954729190392890625 : Int) * 11091156174983523176381300080640000) * (11091156174983523176381300080640000 : Int) = (-2145982166184508238928121588619357 : Int) * 11091156174983523176381300080640000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.lo)) = N3.frac (-2145982166184508238928121588619357) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1677938316367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-521084939185 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-521084939185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2218231234996704635276260016128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10764521709685509460911 : Int) * (-521084939185 : Int) * (2218231234996704635276260016128000 : Int) = (-1121846028089417184582910113939507 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1121846028089417184582910113939507) (2218231234996704635276260016128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (404540666049 : Int) * (2166241440426469370386972672 : Int) = (676415619978200624397890625 : Int) * 1008734777768361089 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.hi) = N3.frac (676415619978200624397890625) (2166241440426469370386972672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2218231234996704635276260016128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2218231234996704635276260016128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1121846028089417184582910113939507 : Int) * 2166241440426469370386972672 + (676415619978200624397890625 : Int) * 2218231234996704635276260016128000) * (2218231234996704635276260016128000 : Int) = (-429196433231739745199470113939507 : Int) * 2218231234996704635276260016128000 * 2166241440426469370386972672 := rfl
  have hBridge77 : ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.hi)) = N3.frac (-429196433231739745199470113939507) (2218231234996704635276260016128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11091156174983523176381300080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-212739980170 : Int) * 11091156174983523176381300080640000 ≤ (-2145982166184508238928121588619357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8572573682151094149256749376339968 rfl
  have hInt80 : (-2145982166184508238928121588619357 : Int) * 1099511627776 < ((-212739980170 : Int)+1) * 11091156174983523176381300080640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2518582492832429027124550704300031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.lo))) = N3.frac (-212739980170) 1099511627776 := root129_rdn_cert (-212739980170 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2218231234996704635276260016128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-212739980166 : Int)-1) * 2218231234996704635276260016128000 < (-429196433231739745199470113939507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735392946363657606714290568429567 rfl
  have hInt84 : (-429196433231739745199470113939507 : Int) * 1099511627776 ≤ (-212739980166 : Int) * 2218231234996704635276260016128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1482838288633047028561969447698432 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.hi))) = N3.frac (-212739980166) 1099511627776 := root129_rup_cert (-212739980166 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P00.g.lo = N3.frac (-106369990085) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-212739980170 : Int) * 549755813888 = (-106369990085 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.lo))) = q11EdgeS003G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P00.g.hi = N3.frac (-106369990083) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-212739980166 : Int) * 549755813888 = (-106369990083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P00AtanValue.hi))) = q11EdgeS003G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P00.l.lo = N3.frac (1677938316365) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1677938316365 : Int) * 2199023255552 = (1677938316365 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.lo) = q11EdgeS003G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P00.l.hi = N3.frac (1677938316367) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1677938316367 : Int) * 2199023255552 = (1677938316367 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P00LogValue.hi) = q11EdgeS003G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P00.a.lo = N3.frac (809081332097) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809081332097 : Int) * 549755813888 = (809081332097 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082P00AtanValue.lo = q11EdgeS003G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P00.a.hi = N3.frac (404540666049) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404540666049 : Int) * 274877906944 = (404540666049 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G001082P00AtanValue.hi = q11EdgeS003G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P00_exact : edge (q11EdgeS003G001082X - pinnedEdge 0) q11EdgeS003G001082Y = q11EdgeS003G001082P00 := by
  rw [q11EdgeS003G001082P00U_exact]
  exact q11EdgeS003G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
