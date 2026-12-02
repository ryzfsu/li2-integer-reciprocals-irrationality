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
def q11EdgeS003G001082P04U : Rat := ((8242684765264606738411 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082P04LogArgument : Rat := ((69087003341901804758525896742842507382804921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082P04AtanArgument : Rat := ((201041091835722115571 : Rat) / 26100423850000000000)
theorem q11EdgeS003G001082P04U_exact : q11EdgeS003G001082X - pinnedEdge 4 = q11EdgeS003G001082P04U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (24 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (8242684765264606738411 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 4) = N3.frac (8242684765264606738411) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P04U = N3.frac (8242684765264606738411) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8242684765264606738411 : Int) * 5043673888841805445000 = (8242684765264606738411 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 4) = q11EdgeS003G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P04LogArgument_exact : q11EdgeS003G001082P04U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P04LogArgument := by
  have hBridge1 : q11EdgeS003G001082P04U = N3.frac (8242684765264606738411) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8242684765264606738411 : Int) * (8242684765264606738411 : Int) * (25438646296984620828154076727231648025000000 : Int) = (67941852139525245087903396742842507382804921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082P04U * q11EdgeS003G001082P04U) = N3.frac (67941852139525245087903396742842507382804921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04U ^ 2) = (q11EdgeS003G001082P04U * q11EdgeS003G001082P04U) := pow_two q11EdgeS003G001082P04U
  have hBridge8 : (q11EdgeS003G001082P04U ^ 2) = N3.frac (67941852139525245087903396742842507382804921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67941852139525245087903396742842507382804921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P04U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P04LogArgument = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 = (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P04U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P04AtanArgument_exact : q11EdgeS003G001082P04U / q11EdgeS003G001082Y = q11EdgeS003G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P04U = N3.frac (8242684765264606738411) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8242684765264606738411 : Int) * 1008734777768361089 * (26100423850000000000 : Int) = (201041091835722115571 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P04U / q11EdgeS003G001082Y) = N3.frac (201041091835722115571) (26100423850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P04AtanArgument = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hInt10 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201041091835722115571 : Int) * 26100423850000000000 = (201041091835722115571 : Int) * 26100423850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P04U / q11EdgeS003G001082Y) = q11EdgeS003G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P04LogK : Int := 2
def q11EdgeS003G001082P04LogDown : Rat := ((373260641583 : Rat) / 549755813888)
def q11EdgeS003G001082P04LogUp : Rat := ((746521283167 : Rat) / 1099511627776)
def q11EdgeS003G001082P04LogY : Rat := ((-176495172305 : Rat) / 923016455471)
theorem q11EdgeS003G001082P04LogK_exact : logRed q11EdgeS003G001082P04LogArgument = q11EdgeS003G001082P04LogK := by
  have hBridge1 : q11EdgeS003G001082P04LogArgument = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1429383374057320057651466671459060079673481 : Int) * 69087003341901804758525896742842507382804921 + (-3881960257927031690544110561485226399959024 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P04LogArgument.num = (69087003341901804758525896742842507382804921 : Int) ∧ q11EdgeS003G001082P04LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (1429383374057320057651466671459060079673481) (-3881960257927031690544110561485226399959024) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69087003341901804758525896742842507382804921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69087003341901804758525896742842507382804921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69087003341901804758525896742842507382804921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50877292593969241656308153454463296050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69087003341901804758525896742842507382804921 : Int) * 1 * (50877292593969241656308153454463296050000000 : Int) = (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P04LogArgument / pow2z (1 : Int)) = N3.frac (69087003341901804758525896742842507382804921) (50877292593969241656308153454463296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50877292593969241656308153454463296050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50877292593969241656308153454463296049999999 rfl
  have hInt41 : (4 : Int) * 50877292593969241656308153454463296050000000 < (69087003341901804758525896742842507382804921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3751839649828447650345076410674337948414762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69087003341901804758525896742842507382804921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G001082P04LogDown_exact : rdn (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK) = q11EdgeS003G001082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogArgument = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69087003341901804758525896742842507382804921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK) = N3.frac (69087003341901804758525896742842507382804921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746521283166 : Int) * 101754585187938483312616306908926592100000000 ≤ (69087003341901804758525896742842507382804921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96511388792747591704911135481657652773085696 rfl
  have hInt18 : (69087003341901804758525896742842507382804921 : Int) * 1099511627776 < ((746521283166 : Int)+1) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5243196395190891607705171427268939326914303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK)) = N3.frac (746521283166) 1099511627776 := root129_rdn_cert (746521283166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P04LogDown = N3.frac (373260641583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746521283166 : Int) * 549755813888 = (373260641583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK)) = q11EdgeS003G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P04LogUp_exact : rup (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK) = q11EdgeS003G001082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogArgument = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69087003341901804758525896742842507382804921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (69087003341901804758525896742842507382804921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK) = N3.frac (69087003341901804758525896742842507382804921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101754585187938483312616306908926592100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746521283167 : Int)-1) * 101754585187938483312616306908926592100000000 < (69087003341901804758525896742842507382804921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96511388792747591704911135481657652773085695 rfl
  have hInt18 : (69087003341901804758525896742842507382804921 : Int) * 1099511627776 ≤ (746521283167 : Int) * 101754585187938483312616306908926592100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5243196395190891607705171427268939326914304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK)) = N3.frac (746521283167) 1099511627776 := root129_rup_cert (746521283167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P04LogUp = N3.frac (746521283167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746521283167 : Int) * 1099511627776 = (746521283167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P04LogArgument / pow2z q11EdgeS003G001082P04LogK)) = q11EdgeS003G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P04LogY_exact : logCoordinate q11EdgeS003G001082P04LogDown = q11EdgeS003G001082P04LogY := by
  have hBridge1 : q11EdgeS003G001082P04LogDown = N3.frac (373260641583) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373260641583 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176495172305 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P04LogDown - (1 : Rat)) = N3.frac (-176495172305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373260641583 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923016455471 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P04LogDown + (1 : Rat)) = N3.frac (923016455471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176495172305 : Int) * 549755813888 * (923016455471 : Int) = (-176495172305 : Int) * 549755813888 * (923016455471 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P04LogDown - (1 : Rat)) / (q11EdgeS003G001082P04LogDown + (1 : Rat))) = N3.frac (-176495172305) (923016455471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P04LogDown = ((q11EdgeS003G001082P04LogDown - (1 : Rat)) / (q11EdgeS003G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P04LogDown = N3.frac (-176495172305) (923016455471) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt23 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176495172305 : Int) * 923016455471 = (-176495172305 : Int) * 923016455471 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P04LogDown = q11EdgeS003G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P04LogH0 : Rat := ((314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068 : Rat) / 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293)
def q11EdgeS003G001082P04LogH1 : Rat := ((124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431 : Rat) / 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973)
def q11EdgeS003G001082P04LogH2 : Rat := ((440058377556374436210157504760571886412436256095740678690566746385637055328 : Rat) / 2142692753965902127867308805531837747026220780209749061911579324121394652265)
def q11EdgeS003G001082P04LogH3 : Rat := ((73962278669437396281434540384199614307085095603119 : Rat) / 503003502663302655360188894639968956756879548351733)
def q11EdgeS003G001082P04LogH4 : Rat := ((9651908060395478535267476 : Rat) / 84343978329954604057352259)
def q11EdgeS003G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P04LogP1 : Rat := ((31150545846971639013025 : Rat) / 851959377070248525831841)
def q11EdgeS003G001082P04LogP2 : Rat := ((970356506564282026958938989659932196119650625 : Rat) / 725834780177925909610662185627660832261009449281)
def q11EdgeS003G001082P04LogP3 : Rat := ((30227134845637903465178742879310767746591007294991171818082824390625 : Rat) / 618381747176306530409035730312218686010453327621861201128882921824356321)
def q11EdgeS003G001082P04LogP4 : Rat := ((941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625 : Rat) / 526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961)
def q11EdgeS003G001082P04LogP5 : Rat := ((29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625 : Rat) / 448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201)
def q11EdgeS003G001082P04LogP6 : Rat := ((913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625 : Rat) / 382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041)
theorem q11EdgeS003G001082P04LogH6_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 6 0 = q11EdgeS003G001082P04LogH6 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P04LogH5_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 5 1 = q11EdgeS003G001082P04LogH5 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 851959377070248525831841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH6)) = q11EdgeS003G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 5 0 q11EdgeS003G001082P04LogH6 q11EdgeS003G001082P04LogH5 q11EdgeS003G001082P04LogH6_exact hBridge32
theorem q11EdgeS003G001082P04LogH4_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 4 2 = q11EdgeS003G001082P04LogH4 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH4 = N3.frac (9651908060395478535267476) (84343978329954604057352259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9371553147772733784150251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (1 : Int) * (9371553147772733784150251 : Int) = (31150545846971639013025 : Int) * 851959377070248525831841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH5) = N3.frac (31150545846971639013025) (9371553147772733784150251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9371553147772733784150251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84343978329954604057352259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9371553147772733784150251 + (31150545846971639013025 : Int) * 9) * (84343978329954604057352259 : Int) = (9651908060395478535267476 : Int) * 9 * 9371553147772733784150251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH5)) = N3.frac (9651908060395478535267476) (84343978329954604057352259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84343978329954604057352259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84343978329954604057352259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9651908060395478535267476 : Int) * 84343978329954604057352259 = (9651908060395478535267476 : Int) * 84343978329954604057352259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH5)) = q11EdgeS003G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 4 1 q11EdgeS003G001082P04LogH5 q11EdgeS003G001082P04LogH4 q11EdgeS003G001082P04LogH5_exact hBridge32
theorem q11EdgeS003G001082P04LogH3_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 3 3 = q11EdgeS003G001082P04LogH3 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH3 = N3.frac (73962278669437396281434540384199614307085095603119) (503003502663302655360188894639968956756879548351733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH4 = N3.frac (9651908060395478535267476) (84343978329954604057352259) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84343978329954604057352259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71857643237614665051455556377138422393839935478819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (9651908060395478535267476 : Int) * (71857643237614665051455556377138422393839935478819 : Int) = (300662204546104461425569143865884559035022874900 : Int) * 851959377070248525831841 * 84343978329954604057352259 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH4) = N3.frac (300662204546104461425569143865884559035022874900) (71857643237614665051455556377138422393839935478819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71857643237614665051455556377138422393839935478819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503003502663302655360188894639968956756879548351733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71857643237614665051455556377138422393839935478819 + (300662204546104461425569143865884559035022874900 : Int) * 7) * (503003502663302655360188894639968956756879548351733 : Int) = (73962278669437396281434540384199614307085095603119 : Int) * 7 * 71857643237614665051455556377138422393839935478819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH4)) = N3.frac (73962278669437396281434540384199614307085095603119) (503003502663302655360188894639968956756879548351733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503003502663302655360188894639968956756879548351733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503003502663302655360188894639968956756879548351733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73962278669437396281434540384199614307085095603119 : Int) * 503003502663302655360188894639968956756879548351733 = (73962278669437396281434540384199614307085095603119 : Int) * 503003502663302655360188894639968956756879548351733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH4)) = q11EdgeS003G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 3 2 q11EdgeS003G001082P04LogH4 q11EdgeS003G001082P04LogH3 q11EdgeS003G001082P04LogH4_exact hBridge32
theorem q11EdgeS003G001082P04LogH2_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 2 4 = q11EdgeS003G001082P04LogH2 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH2 = N3.frac (440058377556374436210157504760571886412436256095740678690566746385637055328) (2142692753965902127867308805531837747026220780209749061911579324121394652265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH3 = N3.frac (73962278669437396281434540384199614307085095603119) (503003502663302655360188894639968956756879548351733) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503003502663302655360188894639968956756879548351733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428538550793180425573461761106367549405244156041949812382315864824278930453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (73962278669437396281434540384199614307085095603119 : Int) * (428538550793180425573461761106367549405244156041949812382315864824278930453 : Int) = (2303965352638802127339148730840867401438420010758173261650176312271624975 : Int) * 851959377070248525831841 * 503003502663302655360188894639968956756879548351733 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH3) = N3.frac (2303965352638802127339148730840867401438420010758173261650176312271624975) (428538550793180425573461761106367549405244156041949812382315864824278930453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428538550793180425573461761106367549405244156041949812382315864824278930453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2142692753965902127867308805531837747026220780209749061911579324121394652265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 428538550793180425573461761106367549405244156041949812382315864824278930453 + (2303965352638802127339148730840867401438420010758173261650176312271624975 : Int) * 5) * (2142692753965902127867308805531837747026220780209749061911579324121394652265 : Int) = (440058377556374436210157504760571886412436256095740678690566746385637055328 : Int) * 5 * 428538550793180425573461761106367549405244156041949812382315864824278930453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH3)) = N3.frac (440058377556374436210157504760571886412436256095740678690566746385637055328) (2142692753965902127867308805531837747026220780209749061911579324121394652265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2142692753965902127867308805531837747026220780209749061911579324121394652265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2142692753965902127867308805531837747026220780209749061911579324121394652265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440058377556374436210157504760571886412436256095740678690566746385637055328 : Int) * 2142692753965902127867308805531837747026220780209749061911579324121394652265 = (440058377556374436210157504760571886412436256095740678690566746385637055328 : Int) * 2142692753965902127867308805531837747026220780209749061911579324121394652265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH3)) = q11EdgeS003G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 2 3 q11EdgeS003G001082P04LogH3 q11EdgeS003G001082P04LogH2 q11EdgeS003G001082P04LogH3_exact hBridge32
theorem q11EdgeS003G001082P04LogH1_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 1 5 = q11EdgeS003G001082P04LogH1 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH1 = N3.frac (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431) (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH2 = N3.frac (440058377556374436210157504760571886412436256095740678690566746385637055328) (2142692753965902127867308805531837747026220780209749061911579324121394652265) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2142692753965902127867308805531837747026220780209749061911579324121394652265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (440058377556374436210157504760571886412436256095740678690566746385637055328 : Int) * (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) = (2741611733082759442469834462284347212054931773342261789767249258791617562149465688392553047529440 : Int) * 851959377070248525831841 * 2142692753965902127867308805531837747026220780209749061911579324121394652265 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH2) = N3.frac (2741611733082759442469834462284347212054931773342261789767249258791617562149465688392553047529440) (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 + (2741611733082759442469834462284347212054931773342261789767249258791617562149465688392553047529440 : Int) * 3) * (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) = (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431 : Int) * 3 * 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH2)) = N3.frac (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431) (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431 : Int) * 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 = (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431 : Int) * 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH2)) = q11EdgeS003G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 1 4 q11EdgeS003G001082P04LogH2 q11EdgeS003G001082P04LogH1 q11EdgeS003G001082P04LogH2_exact hBridge32
theorem q11EdgeS003G001082P04LogH0_exact : hsum (q11EdgeS003G001082P04LogY ^ 2) 0 6 = q11EdgeS003G001082P04LogH0 := by
  have hBridge1 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt2 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge6 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge8 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P04LogH0 = N3.frac (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068) (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P04LogH1 = N3.frac (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431) (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973) := rfl
  have hInt19 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31150545846971639013025 : Int) * (124440757327864443667635098232704912003850673436160683761143658079753248073111865070123833584847431 : Int) * (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) = (3876397516373513300372081258272799615948020453886588677061205986520488647250731825446754878599216524359732131452046788775 : Int) * 851959377070248525831841 * 365097436784345052675495791311261694375387224988455265914129226462884891532887198145193841611953973 := rfl
  have hBridge23 : ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH1) = N3.frac (3876397516373513300372081258272799615948020453886588677061205986520488647250731825446754878599216524359732131452046788775) (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 + (3876397516373513300372081258272799615948020453886588677061205986520488647250731825446754878599216524359732131452046788775 : Int) * 1) * (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) = (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068 : Int) * 1 * 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH1)) = N3.frac (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068) (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068 : Int) * 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 = (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068 : Int) * 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P04LogY ^ 2) * q11EdgeS003G001082P04LogH1)) = q11EdgeS003G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 0 5 q11EdgeS003G001082P04LogH1 q11EdgeS003G001082P04LogH0 q11EdgeS003G001082P04LogH1_exact hBridge32
theorem q11EdgeS003G001082P04LogP0_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P04LogP0 := by
  have hBridge1 : q11EdgeS003G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P04LogP1_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P04LogP1 := by
  have hBridge1 : q11EdgeS003G001082P04LogP1 = N3.frac (31150545846971639013025) (851959377070248525831841) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31150545846971639013025 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 1 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP0 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31150545846971639013025 : Int) * 851959377070248525831841 = (31150545846971639013025 : Int) * 851959377070248525831841 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP0 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 0 q11EdgeS003G001082P04LogP0 q11EdgeS003G001082P04LogP1 q11EdgeS003G001082P04LogP0_exact hBridge19
theorem q11EdgeS003G001082P04LogP2_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P04LogP2 := by
  have hBridge1 : q11EdgeS003G001082P04LogP2 = N3.frac (970356506564282026958938989659932196119650625) (725834780177925909610662185627660832261009449281) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP1 = N3.frac (31150545846971639013025) (851959377070248525831841) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (725834780177925909610662185627660832261009449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31150545846971639013025 : Int) * (31150545846971639013025 : Int) * (725834780177925909610662185627660832261009449281 : Int) = (970356506564282026958938989659932196119650625 : Int) * 851959377070248525831841 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP1 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (970356506564282026958938989659932196119650625) (725834780177925909610662185627660832261009449281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (725834780177925909610662185627660832261009449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (725834780177925909610662185627660832261009449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (970356506564282026958938989659932196119650625 : Int) * 725834780177925909610662185627660832261009449281 = (970356506564282026958938989659932196119650625 : Int) * 725834780177925909610662185627660832261009449281 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP1 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 1 q11EdgeS003G001082P04LogP1 q11EdgeS003G001082P04LogP2 q11EdgeS003G001082P04LogP1_exact hBridge19
theorem q11EdgeS003G001082P04LogP3_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P04LogP3 := by
  have hBridge1 : q11EdgeS003G001082P04LogP3 = N3.frac (30227134845637903465178742879310767746591007294991171818082824390625) (618381747176306530409035730312218686010453327621861201128882921824356321) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP2 = N3.frac (970356506564282026958938989659932196119650625) (725834780177925909610662185627660832261009449281) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (725834780177925909610662185627660832261009449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618381747176306530409035730312218686010453327621861201128882921824356321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (970356506564282026958938989659932196119650625 : Int) * (31150545846971639013025 : Int) * (618381747176306530409035730312218686010453327621861201128882921824356321 : Int) = (30227134845637903465178742879310767746591007294991171818082824390625 : Int) * 725834780177925909610662185627660832261009449281 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP2 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (30227134845637903465178742879310767746591007294991171818082824390625) (618381747176306530409035730312218686010453327621861201128882921824356321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618381747176306530409035730312218686010453327621861201128882921824356321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618381747176306530409035730312218686010453327621861201128882921824356321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30227134845637903465178742879310767746591007294991171818082824390625 : Int) * 618381747176306530409035730312218686010453327621861201128882921824356321 = (30227134845637903465178742879310767746591007294991171818082824390625 : Int) * 618381747176306530409035730312218686010453327621861201128882921824356321 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP2 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 2 q11EdgeS003G001082P04LogP2 q11EdgeS003G001082P04LogP3 q11EdgeS003G001082P04LogP2_exact hBridge19
theorem q11EdgeS003G001082P04LogP4_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P04LogP4 := by
  have hBridge1 : q11EdgeS003G001082P04LogP4 = N3.frac (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625) (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP3 = N3.frac (30227134845637903465178742879310767746591007294991171818082824390625) (618381747176306530409035730312218686010453327621861201128882921824356321) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (618381747176306530409035730312218686010453327621861201128882921824356321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30227134845637903465178742879310767746591007294991171818082824390625 : Int) * (31150545846971639013025 : Int) * (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 : Int) = (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625 : Int) * 618381747176306530409035730312218686010453327621861201128882921824356321 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP3 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625) (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625 : Int) * 526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 = (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625 : Int) * 526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP3 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 3 q11EdgeS003G001082P04LogP3 q11EdgeS003G001082P04LogP4 q11EdgeS003G001082P04LogP3_exact hBridge19
theorem q11EdgeS003G001082P04LogP5_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P04LogP5 := by
  have hBridge1 : q11EdgeS003G001082P04LogP5 = N3.frac (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625) (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP4 = N3.frac (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625) (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941591749831637508475361892896052616758105044019495633520897990216741265432361272062890625 : Int) * (31150545846971639013025 : Int) * (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 : Int) = (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625 : Int) * 526836128115938026948767375629526254509938275596616545330633804419747318229274456197970911416961 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP4 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625) (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625 : Int) * 448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 = (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625 : Int) * 448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP4 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 4 q11EdgeS003G001082P04LogP4 q11EdgeS003G001082P04LogP5 q11EdgeS003G001082P04LogP4_exact hBridge19
theorem q11EdgeS003G001082P04LogP6_exact : (q11EdgeS003G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P04LogP6 := by
  have hBridge1 : q11EdgeS003G001082P04LogP6 = N3.frac (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625) (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041) := rfl
  have hBridge2 : q11EdgeS003G001082P04LogP5 = N3.frac (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625) (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201) := rfl
  have hBridge3 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hInt4 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge8 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge10 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge9.trans hBridge8
  have hInt11 : (448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29331096972260674267493869184754399452894835389278460609929924159548400694496725406406442465628514302603525390625 : Int) * (31150545846971639013025 : Int) * (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 : Int) = (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625 : Int) * 448842979527756206564980631291907333578615221924886246047286407439225537496038893345076257666158738231420491156521255201 * 851959377070248525831841 := rfl
  have hBridge15 : (q11EdgeS003G001082P04LogP5 * (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625) (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625 : Int) * 382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 = (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625 : Int) * 382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 := rfl
  have hBridge19 : (q11EdgeS003G001082P04LogP5 * (q11EdgeS003G001082P04LogY ^ 2)) = q11EdgeS003G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04LogY ^ 2) 5 q11EdgeS003G001082P04LogP5 q11EdgeS003G001082P04LogP6 q11EdgeS003G001082P04LogP5_exact hBridge19
def q11EdgeS003G001082P04LogPositive : QI := ⟨((274629720223 : Rat) / 274877906944), ((1098518882981 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P04LogPositive_exact : logPos q11EdgeS003G001082P04LogArgument q11EdgeS003G001082P04LogK = q11EdgeS003G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P04LogArgument q11EdgeS003G001082P04LogK q11EdgeS003G001082P04LogDown q11EdgeS003G001082P04LogUp q11EdgeS003G001082P04LogY q11EdgeS003G001082P04LogH0 q11EdgeS003G001082P04LogP6 q11EdgeS003G001082P04LogPositive
    q11EdgeS003G001082P04LogDown_exact q11EdgeS003G001082P04LogUp_exact q11EdgeS003G001082P04LogY_exact q11EdgeS003G001082P04LogH0_exact q11EdgeS003G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04LogDown = N3.frac (373260641583) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P04LogUp = N3.frac (746521283167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P04LogY = N3.frac (-176495172305) (923016455471) := rfl
  have hBridge7 : q11EdgeS003G001082P04LogH0 = N3.frac (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068) (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293) := rfl
  have hBridge8 : q11EdgeS003G001082P04LogP6 = N3.frac (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625) (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373260641583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373260641582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923016455471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923016455470 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176495172305 : Int) * 1 < (0 : Int) * 923016455471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176495172304 rfl
  have hBridge16 : q11EdgeS003G001082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082P04LogY) = N3.frac (176495172305) (923016455471) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176495172305) (923016455471))
  have hInt18 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176495172305 : Int) * (314924582329108564449903658743564581785928369247832757187830686341903786132005684913584601441247222118734132502921276643068 : Int) * (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) = (-55582668421256174299636943790595350672202692154783905727689404235080718875100212834062653266567679801948587884587791636968858643831740 : Int) * 923016455471 * 311048184812735051149531577485291782169980348793946168510769480355383297484754953088137846562648005594374400371469229854293 := rfl
  have hBridge22 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0) = N3.frac (-55582668421256174299636943790595350672202692154783905727689404235080718875100212834062653266567679801948587884587791636968858643831740) (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-55582668421256174299636943790595350672202692154783905727689404235080718875100212834062653266567679801948587884587791636968858643831740 : Int) * (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) = (-111165336842512348599273887581190701344405384309567811455378808470161437750200425668125306533135359603897175769175583273937717287663480 : Int) * 1 * 287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) = N3.frac (-111165336842512348599273887581190701344405384309567811455378808470161437750200425668125306533135359603897175769175583273937717287663480) (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352957786883323881662020394447602829774894337664418998226200495954711713118354192005245176511772398399432464826895261642230877377130559175151927714820179311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176495172305 : Int) * (913679680976377162145508166911907322302511113271779281926685590513239125514695195349654890958297511757422571965167906692182402587890625 : Int) * (352957786883323881662020394447602829774894337664418998226200495954711713118354192005245176511772398399432464826895261642230877377130559175151927714820179311 : Int) = (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 923016455471 * 382395985240821489594780271656653533684413592928915006132454624621319004460990829144122350435118484799376256500637407195986184870150625972655041 := rfl
  have hBridge32 : ((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) = N3.frac (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625) (352957786883323881662020394447602829774894337664418998226200495954711713118354192005245176511772398399432464826895261642230877377130559175151927714820179311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923016455471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176495172305 : Int) * (-176495172305 : Int) * (851959377070248525831841 : Int) = (31150545846971639013025 : Int) * 923016455471 * 923016455471 := rfl
  have hBridge37 : (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) = N3.frac (31150545846971639013025) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082P04LogY ^ 2) = (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogY) := pow_two q11EdgeS003G001082P04LogY
  have hBridge39 : (q11EdgeS003G001082P04LogY ^ 2) = N3.frac (31150545846971639013025) (851959377070248525831841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 851959377070248525831841 - (31150545846971639013025 : Int) * 1) * (851959377070248525831841 : Int) = (820808831223276886818816 : Int) * 1 * 851959377070248525831841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2)) = N3.frac (820808831223276886818816) (851959377070248525831841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (352957786883323881662020394447602829774894337664418998226200495954711713118354192005245176511772398399432464826895261642230877377130559175151927714820179311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (851959377070248525831841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (340052444189445597974010024733691154443964247081761749858516541666871172288810764339058299605843794090260887528658961418727560608718776654141933400449089536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (820808831223276886818816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 851959377070248525831841 * (340052444189445597974010024733691154443964247081761749858516541666871172288810764339058299605843794090260887528658961418727560608718776654141933400449089536 : Int) = (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 352957786883323881662020394447602829774894337664418998226200495954711713118354192005245176511772398399432464826895261642230877377130559175151927714820179311 * (820808831223276886818816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))) = N3.frac (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625) (340052444189445597974010024733691154443964247081761749858516541666871172288810764339058299605843794090260887528658961418727560608718776654141933400449089536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (340052444189445597974010024733691154443964247081761749858516541666871172288810764339058299605843794090260887528658961418727560608718776654141933400449089536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * (170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 : Int) = (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 1 * 340052444189445597974010024733691154443964247081761749858516541666871172288810764339058299605843794090260887528658961418727560608718776654141933400449089536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2)))) = N3.frac (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625) (170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G001082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746521283167 : Int) * 549755813888 - (373260641583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746521283166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373260641583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (746521283166 : Int) = (1 : Int) * 1099511627776 * (373260641583 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) / q11EdgeS003G001082P04LogDown) = N3.frac (1) (746521283166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-111165336842512348599273887581190701344405384309567811455378808470161437750200425668125306533135359603897175769175583273937717287663480 : Int) * 170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 - (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003) * (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) = (-15207581738291812561123832423763614801187793679855930983654841179397757302849469363494228480405359977092745362932371876620863398116479684253180058072228157655 : Int) * 287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 * 170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) = N3.frac (-15207581738291812561123832423763614801187793679855930983654841179397757302849469363494228480405359977092745362932371876620863398116479684253180058072228157655) (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15207581738291812561123832423763614801187793679855930983654841179397757302849469363494228480405359977092745362932371876620863398116479684253180058072228157655 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) * (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Int) = (18711373819875748453174058351944121150095489345132098001921095743162975135135224789548025735067473180964311078592290843182342179975280668029807395812013296662254612395776061 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogK : Rat) * L2.lo)) = N3.frac (18711373819875748453174058351944121150095489345132098001921095743162975135135224789548025735067473180964311078592290843182342179975280668029807395812013296662254612395776061) (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-111165336842512348599273887581190701344405384309567811455378808470161437750200425668125306533135359603897175769175583273937717287663480 : Int) * 170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 + (161260052725503117867538387400901782605972868271080056657579545675194812841383650312792974701970705907079060201688572149892895741238633765869140625 : Int) * 287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003) * (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) = (-15207581663789668201941391968960879821971170115896465842415855003596007200909465830774982035895005664782279233861846063440743064865961851800931258240685188905 : Int) * 287102593026539240813082520652461208414739898365512462201591720448390456657974466458423880590102223267546837608574554256651698652687003 * 170026222094722798987005012366845577221982123540880874929258270833435586144405382169529149802921897045130443764329480709363780304359388327070966700224544768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) = N3.frac (-15207581663789668201941391968960879821971170115896465842415855003596007200909465830774982035895005664782279233861846063440743064865961851800931258240685188905) (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746521283166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15207581663789668201941391968960879821971170115896465842415855003596007200909465830774982035895005664782279233861846063440743064865961851800931258240685188905 : Int) * 746521283166 + (1 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) * (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) = (-15207581663737056095375171864455157885964703322422334733388602102073392903374736808175109788810547872319776909371989895945188907651664395324082706116557023017 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 * 746521283166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) / q11EdgeS003G001082P04LogDown)) = N3.frac (-15207581663737056095375171864455157885964703322422334733388602102073392903374736808175109788810547872319776909371989895945188907651664395324082706116557023017) (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15207581663737056095375171864455157885964703322422334733388602102073392903374736808175109788810547872319776909371989895945188907651664395324082706116557023017 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408) * (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Int) = (18711373855426226656865165469557064250240393802771353004392444895918832299371317298075860595103144124861220277720123206840543757869460731762347249125595322211717305903687619 : Int) * 39276057303880966565998157856741328338277870537943482108658660562523620399357643281161233604474958217425132509560110043863033250307018703553393307751869841408 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) / q11EdgeS003G001082P04LogDown)) + ((q11EdgeS003G001082P04LogK : Rat) * L2.hi)) = N3.frac (18711373855426226656865165469557064250240393802771353004392444895918832299371317298075860595103144124861220277720123206840543757869460731762347249125595322211717305903687619) (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098518880892 : Int) * 18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 ≤ (18711373819875748453174058351944121150095489345132098001921095743162975135135224789548025735067473180964311078592290843182342179975280668029807395812013296662254612395776061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16806162764065990058910141759747300513741810616713060716002286959019219608216478940148652315857950005902591132974594258792961408714225439744056668109188573443683976883470336 rfl
  have hInt115 : (18711373819875748453174058351944121150095489345132098001921095743162975135135224789548025735067473180964311078592290843182342179975280668029807395812013296662254612395776061 : Int) * 1099511627776 < ((1098518880892 : Int)+1) * 18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922120786139701548564260599614981446878054103604532910334125739022515277646655101237586547359860728572131018571936485694340060281354615279801072174715426556316023116529663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogK : Rat) * L2.lo))) = N3.frac (1098518880892) 1099511627776 := root129_rdn_cert (1098518880892 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098518882981 : Int)-1) * 18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 < (18711373855426226656865165469557064250240393802771353004392444895918832299371317298075860595103144124861220277720123206840543757869460731762347249125595322211717305903687619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314267890199592034544562977694248430399980556801578675003560415254223547151468888419594865466142690994220376101202772469074297355386965537935236502583514512908647707705343 rfl
  have hInt119 : (18711373855426226656865165469557064250240393802771353004392444895918832299371317298075860595103144124861220277720123206840543757869460731762347249125595322211717305903687619 : Int) * 1099511627776 ≤ (1098518882981 : Int) * 18728283550205691607474402359362281960619864720317593626336412698041734885863134041386238863217810734474722151546530744487301468995580055023857740283904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18414015660006099572929839381668033530219884163516014951332852282787511338711665152966643997751668043480501775445327972018227171640193089485922503781320485487091352292294656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) / q11EdgeS003G001082P04LogDown)) + ((q11EdgeS003G001082P04LogK : Rat) * L2.hi))) = N3.frac (1098518882981) 1099511627776 := root129_rup_cert (1098518882981 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082P04LogPositive.lo = N3.frac (274629720223) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G001082P04LogPositive.hi = N3.frac (1098518882981) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098518880892 : Int) * 274877906944 = (274629720223 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogK : Rat) * L2.lo))) = q11EdgeS003G001082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098518882981 : Int) * 1099511627776 = (1098518882981 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082P04LogY * q11EdgeS003G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P04LogY) * q11EdgeS003G001082P04LogP6) / ((1 : Rat) - (q11EdgeS003G001082P04LogY ^ 2))))) + ((q11EdgeS003G001082P04LogUp - q11EdgeS003G001082P04LogDown) / q11EdgeS003G001082P04LogDown)) + ((q11EdgeS003G001082P04LogK : Rat) * L2.hi))) = q11EdgeS003G001082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082P04LogValue : QI := ⟨((274629720223 : Rat) / 274877906944), ((1098518882981 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P04LogValue_exact : logI q11EdgeS003G001082P04LogArgument = q11EdgeS003G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P04LogArgument q11EdgeS003G001082P04LogK q11EdgeS003G001082P04LogPositive q11EdgeS003G001082P04LogValue q11EdgeS003G001082P04LogK_exact q11EdgeS003G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04LogArgument = N3.frac (69087003341901804758525896742842507382804921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (69087003341901804758525896742842507382804921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69087003341901804758525896742842507382804920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P04LogPositive.lo = N3.frac (274629720223) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G001082P04LogPositive.hi = N3.frac (1098518882981) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082P04LogValue.lo = N3.frac (274629720223) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G001082P04LogValue.hi = N3.frac (1098518882981) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274629720223 : Int) * 274877906944 = (274629720223 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G001082P04LogPositive.lo = q11EdgeS003G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1098518882981 : Int) * 1099511627776 = (1098518882981 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082P04LogPositive.hi = q11EdgeS003G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P04AtanMagnitude : Rat := ((201041091835722115571 : Rat) / 26100423850000000000)
def q11EdgeS003G001082P04AtanReduced : Rat := ((26100423850000000000 : Rat) / 201041091835722115571)
def q11EdgeS003G001082P04AtanRatio : Rat := ((-96639396435722115571 : Rat) / 830264791192888462284)
def q11EdgeS003G001082P04AtanDown : Rat := ((-31994654359 : Rat) / 274877906944)
def q11EdgeS003G001082P04AtanUp : Rat := ((-127978617435 : Rat) / 1099511627776)
def q11EdgeS003G001082P04AtanIndex : Nat := 1
theorem q11EdgeS003G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P04AtanArgument = q11EdgeS003G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P04AtanArgument = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26100423850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26100423849999999999 rfl
  have hInt5 : (0 : Int) * 26100423850000000000 ≤ (201041091835722115571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201041091835722115571 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P04AtanMagnitude = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hInt8 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201041091835722115571 : Int) * 26100423850000000000 = (201041091835722115571 : Int) * 26100423850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P04AtanArgument = q11EdgeS003G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P04AtanMagnitude = q11EdgeS003G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P04AtanMagnitude = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26100423850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26100423849999999999 rfl
  have hInt5 : (1 : Int) * 26100423850000000000 < (201041091835722115571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174940667985722115570 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26100423850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26100423850000000000 * (201041091835722115571 : Int) = (26100423850000000000 : Int) * 1 * (201041091835722115571 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P04AtanMagnitude) = N3.frac (26100423850000000000) (201041091835722115571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P04AtanReduced = N3.frac (26100423850000000000) (201041091835722115571) := rfl
  have hInt14 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26100423850000000000 : Int) * 201041091835722115571 = (26100423850000000000 : Int) * 201041091835722115571 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P04AtanMagnitude) = q11EdgeS003G001082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P04AtanIndex_exact : atIdx q11EdgeS003G001082P04AtanReduced = q11EdgeS003G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P04AtanReduced = N3.frac (26100423850000000000) (201041091835722115571) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (201041091835722115571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201041091835722115570 rfl
  have hInt12 : (1 : Int) * 201041091835722115571 ≤ (26100423850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7762298964277884429 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (201041091835722115571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201041091835722115570 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (26100423850000000000 : Int) * 8 < (3 : Int) * 201041091835722115571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394319884707166346712 rfl
  have hBridge25 : q11EdgeS003G001082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G001082P04AtanIndex]
theorem q11EdgeS003G001082P04AtanRatio_exact : (q11EdgeS003G001082P04AtanReduced - (q11EdgeS003G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P04AtanReduced * ((q11EdgeS003G001082P04AtanIndex : Rat) / 4)) = q11EdgeS003G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P04AtanReduced = N3.frac (26100423850000000000) (201041091835722115571) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G001082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G001082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (804164367342888462284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26100423850000000000 : Int) * 4 - (1 : Int) * 201041091835722115571) * (804164367342888462284 : Int) = (-96639396435722115571 : Int) * 201041091835722115571 * 4 := rfl
  have hBridge16 : (q11EdgeS003G001082P04AtanReduced - ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-96639396435722115571) (804164367342888462284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26100423850000000000 : Int) * (1 : Int) * (201041091835722115571 : Int) = (6525105962500000000 : Int) * 201041091835722115571 * 4 := rfl
  have hBridge22 : (q11EdgeS003G001082P04AtanReduced * ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (6525105962500000000) (201041091835722115571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 201041091835722115571 + (6525105962500000000 : Int) * 1) * (201041091835722115571 : Int) = (207566197798222115571 : Int) * 1 * 201041091835722115571 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P04AtanReduced * ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (207566197798222115571) (201041091835722115571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (804164367342888462284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201041091835722115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830264791192888462284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207566197798222115571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-96639396435722115571 : Int) * 201041091835722115571 * (830264791192888462284 : Int) = (-96639396435722115571 : Int) * 804164367342888462284 * (207566197798222115571 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P04AtanReduced - ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P04AtanReduced * ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-96639396435722115571) (830264791192888462284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P04AtanRatio = N3.frac (-96639396435722115571) (830264791192888462284) := rfl
  have hInt35 : (830264791192888462284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (830264791192888462284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-96639396435722115571 : Int) * 830264791192888462284 = (-96639396435722115571 : Int) * 830264791192888462284 := rfl
  have hBridge38 : ((q11EdgeS003G001082P04AtanReduced - ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P04AtanReduced * ((q11EdgeS003G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P04AtanDown_exact : rdn q11EdgeS003G001082P04AtanRatio = q11EdgeS003G001082P04AtanDown := by
  have hBridge1 : q11EdgeS003G001082P04AtanRatio = N3.frac (-96639396435722115571) (830264791192888462284) := rfl
  have hInt2 : 0 < (830264791192888462284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-127978617436 : Int) * 830264791192888462284 ≤ (-96639396435722115571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324098752989745083728 rfl
  have hInt4 : (-96639396435722115571 : Int) * 1099511627776 < ((-127978617436 : Int)+1) * 830264791192888462284 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506166038203143378555 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P04AtanRatio) = N3.frac (-127978617436) 1099511627776 := root129_rdn_cert (-127978617436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127978617436 : Int) * 274877906944 = (-31994654359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P04AtanRatio) = q11EdgeS003G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P04AtanUp_exact : rup q11EdgeS003G001082P04AtanRatio = q11EdgeS003G001082P04AtanUp := by
  have hBridge1 : q11EdgeS003G001082P04AtanRatio = N3.frac (-96639396435722115571) (830264791192888462284) := rfl
  have hInt2 : 0 < (830264791192888462284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-127978617435 : Int)-1) * 830264791192888462284 < (-96639396435722115571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324098752989745083727 rfl
  have hInt4 : (-96639396435722115571 : Int) * 1099511627776 ≤ (-127978617435 : Int) * 830264791192888462284 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506166038203143378556 rfl
  have hBridge5 : (rup q11EdgeS003G001082P04AtanRatio) = N3.frac (-127978617435) 1099511627776 := root129_rup_cert (-127978617435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P04AtanUp = N3.frac (-127978617435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127978617435 : Int) * 1099511627776 = (-127978617435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P04AtanRatio) = q11EdgeS003G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P04AtanH0 : Rat := ((8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G001082P04AtanH1 : Rat := ((37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G001082P04AtanH2 : Rat := ((296069226715464592363487581884239584211313211449379251885619897591018933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G001082P04AtanH3 : Rat := ((559300506308378330567625078937268646857424432415 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G001082P04AtanH4 : Rat := ((821923579817090658302567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P04AtanP1 : Rat := ((1023657907551877700881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G001082P04AtanP2 : Rat := ((1047875511693488593712202028863698508176161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G001082P04AtanP3 : Rat := ((1072666053675009687570710005103855171843712890169636313212897841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G001082P04AtanP4 : Rat := ((1098043088006890550498616605470497262574159836126680219016194003934742049766608697921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G001082P04AtanP5 : Rat := ((1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G001082P04AtanP6 : Rat := ((1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G001082P04AtanH6_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 6 0 = q11EdgeS003G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P04AtanH5_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 5 1 = q11EdgeS003G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1023657907551877700881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH6)) = q11EdgeS003G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 5 0 q11EdgeS003G001082P04AtanH6 q11EdgeS003G001082P04AtanH5 q11EdgeS003G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aaaea061d4b0c3f5 : q11EdgeS003G001082P04AtanH4 = N3.frac (821923579817090658302567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanH4_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 4 2 = q11EdgeS003G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH4 = N3.frac (821923579817090658302567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aaaea061d4b0c3f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1023657907551877700881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1023657907551877700881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH5) = N3.frac (-1023657907551877700881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1023657907551877700881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821923579817090658302567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH5)) = N3.frac (821923579817090658302567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821923579817090658302567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821923579817090658302567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH5)) = q11EdgeS003G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 4 1 q11EdgeS003G001082P04AtanH5 q11EdgeS003G001082P04AtanH4 q11EdgeS003G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c00b166da067bfe : q11EdgeS003G001082P04AtanH3 = N3.frac (559300506308378330567625078937268646857424432415) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanH3_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 3 3 = q11EdgeS003G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH3 = N3.frac (559300506308378330567625078937268646857424432415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c00b166da067bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH4 = N3.frac (821923579817090658302567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aaaea061d4b0c3f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1023657907551877700881 : Int) * (821923579817090658302567 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-841368571883111761636594994961632450020461527 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH4) = N3.frac (-841368571883111761636594994961632450020461527) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-841368571883111761636594994961632450020461527 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559300506308378330567625078937268646857424432415 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH4)) = N3.frac (559300506308378330567625078937268646857424432415) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559300506308378330567625078937268646857424432415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559300506308378330567625078937268646857424432415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH4)) = q11EdgeS003G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 3 2 q11EdgeS003G001082P04AtanH4 q11EdgeS003G001082P04AtanH3 q11EdgeS003G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e3579aaefd6734d : q11EdgeS003G001082P04AtanH2 = N3.frac (296069226715464592363487581884239584211313211449379251885619897591018933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanH2_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 2 4 = q11EdgeS003G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH2 = N3.frac (296069226715464592363487581884239584211313211449379251885619897591018933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e3579aaefd6734d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH3 = N3.frac (559300506308378330567625078937268646857424432415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c00b166da067bfe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1023657907551877700881 : Int) * (559300506308378330567625078937268646857424432415 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-572532385980340335956056280126816139595089181550123156971386570457615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH3) = N3.frac (-572532385980340335956056280126816139595089181550123156971386570457615) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-572532385980340335956056280126816139595089181550123156971386570457615 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296069226715464592363487581884239584211313211449379251885619897591018933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH3)) = N3.frac (296069226715464592363487581884239584211313211449379251885619897591018933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296069226715464592363487581884239584211313211449379251885619897591018933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296069226715464592363487581884239584211313211449379251885619897591018933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH3)) = q11EdgeS003G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 2 3 q11EdgeS003G001082P04AtanH3 q11EdgeS003G001082P04AtanH2 q11EdgeS003G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f272b25862e8290b : q11EdgeS003G001082P04AtanH1 = N3.frac (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanH1_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 1 5 = q11EdgeS003G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH1 = N3.frac (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f272b25862e8290b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH2 = N3.frac (296069226715464592363487581884239584211313211449379251885619897591018933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e3579aaefd6734d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1023657907551877700881 : Int) * (296069226715464592363487581884239584211313211449379251885619897591018933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-303073605110054973292762023693435205601371495377230924238923495010836476020151430178181779973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH2) = N3.frac (-303073605110054973292762023693435205601371495377230924238923495010836476020151430178181779973) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-303073605110054973292762023693435205601371495377230924238923495010836476020151430178181779973 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH2)) = N3.frac (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH2)) = q11EdgeS003G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 1 4 q11EdgeS003G001082P04AtanH2 q11EdgeS003G001082P04AtanH1 q11EdgeS003G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5743838fa0940f3d : q11EdgeS003G001082P04AtanH0 = N3.frac (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanH0_exact : hsum (-q11EdgeS003G001082P04AtanDown ^ 2) 0 6 = q11EdgeS003G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge8 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (-1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P04AtanH0 = N3.frac (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5743838fa0940f3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P04AtanH1 = N3.frac (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f272b25862e8290b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1023657907551877700881 : Int) * (37341351237551247900948114298111873210629764419569270987516952009058129943606310900091001728507 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-38224769472991429300292356761989696721557018424449880018575972937520002265177878887537233984281169582453640116714667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH1) = N3.frac (-38224769472991429300292356761989696721557018424449880018575972937520002265177878887537233984281169582453640116714667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-38224769472991429300292356761989696721557018424449880018575972937520002265177878887537233984281169582453640116714667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH1)) = N3.frac (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P04AtanDown ^ 2)) * q11EdgeS003G001082P04AtanH1)) = q11EdgeS003G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P04AtanDown ^ 2) 0 5 q11EdgeS003G001082P04AtanH1 q11EdgeS003G001082P04AtanH0 q11EdgeS003G001082P04AtanH1_exact hBridge33
theorem q11EdgeS003G001082P04AtanP0_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62c8b17528baa254 : q11EdgeS003G001082P04AtanP1 = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP1_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP1 = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62c8b17528baa254
  have hBridge2 : q11EdgeS003G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP0 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1023657907551877700881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1023657907551877700881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP0 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 0 q11EdgeS003G001082P04AtanP0 q11EdgeS003G001082P04AtanP1 q11EdgeS003G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d6dbcdba34c2d53 : q11EdgeS003G001082P04AtanP2 = N3.frac (1047875511693488593712202028863698508176161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP2_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP2 = N3.frac (1047875511693488593712202028863698508176161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d6dbcdba34c2d53
  have hBridge2 : q11EdgeS003G001082P04AtanP1 = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62c8b17528baa254
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1023657907551877700881 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1047875511693488593712202028863698508176161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP1 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1047875511693488593712202028863698508176161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1047875511693488593712202028863698508176161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1047875511693488593712202028863698508176161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP1 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 1 q11EdgeS003G001082P04AtanP1 q11EdgeS003G001082P04AtanP2 q11EdgeS003G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c69732359e9cb09d : q11EdgeS003G001082P04AtanP3 = N3.frac (1072666053675009687570710005103855171843712890169636313212897841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP3_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP3 = N3.frac (1072666053675009687570710005103855171843712890169636313212897841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c69732359e9cb09d
  have hBridge2 : q11EdgeS003G001082P04AtanP2 = N3.frac (1047875511693488593712202028863698508176161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d6dbcdba34c2d53
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1047875511693488593712202028863698508176161 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1072666053675009687570710005103855171843712890169636313212897841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP2 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1072666053675009687570710005103855171843712890169636313212897841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1072666053675009687570710005103855171843712890169636313212897841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1072666053675009687570710005103855171843712890169636313212897841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP2 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 2 q11EdgeS003G001082P04AtanP2 q11EdgeS003G001082P04AtanP3 q11EdgeS003G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc4b3a9d11c0982d : q11EdgeS003G001082P04AtanP4 = N3.frac (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP4_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP4 = N3.frac (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc4b3a9d11c0982d
  have hBridge2 : q11EdgeS003G001082P04AtanP3 = N3.frac (1072666053675009687570710005103855171843712890169636313212897841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c69732359e9cb09d
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1072666053675009687570710005103855171843712890169636313212897841 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP3 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP3 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 3 q11EdgeS003G001082P04AtanP3 q11EdgeS003G001082P04AtanP4 q11EdgeS003G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6584e2239d099825 : q11EdgeS003G001082P04AtanP5 = N3.frac (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP5_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP5 = N3.frac (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6584e2239d099825
  have hBridge2 : q11EdgeS003G001082P04AtanP4 = N3.frac (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc4b3a9d11c0982d
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1098043088006890550498616605470497262574159836126680219016194003934742049766608697921 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP4 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP4 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 4 q11EdgeS003G001082P04AtanP4 q11EdgeS003G001082P04AtanP5 q11EdgeS003G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e5f2c72ca182b56f : q11EdgeS003G001082P04AtanP6 = N3.frac (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanP6_exact : (q11EdgeS003G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P04AtanP6 = N3.frac (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e5f2c72ca182b56f
  have hBridge2 : q11EdgeS003G001082P04AtanP5 = N3.frac (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6584e2239d099825
  have hBridge3 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31994654359 : Int) * (-31994654359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1023657907551877700881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P04AtanDown ^ 2) = (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanDown) := pow_two q11EdgeS003G001082P04AtanDown
  have hBridge10 : (q11EdgeS003G001082P04AtanDown ^ 2) = N3.frac (1023657907551877700881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1124020489870935877379007982446354938454040566678131957978222756707546493847539808186795402200018524568401 : Int) * (1023657907551877700881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P04AtanP5 * (q11EdgeS003G001082P04AtanDown ^ 2)) = N3.frac (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P04AtanP5 * (q11EdgeS003G001082P04AtanDown ^ 2)) = q11EdgeS003G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P04AtanDown ^ 2) 5 q11EdgeS003G001082P04AtanP5 q11EdgeS003G001082P04AtanP6 q11EdgeS003G001082P04AtanP5_exact hBridge19
def q11EdgeS003G001082P04AtanSeries : QI := ⟨((-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911 : Rat) / (45045 * 2 ^ 494)), ((-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G001082P04AtanShifted : QI := ⟨((28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G001082P04AtanPositive : QI := ⟨((316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G001082P04AtanValue : QI := ⟨((792578628295 : Rat) / 549755813888), ((99072328537 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_9ab6c8700c68f309 : q11EdgeS003G001082P04AtanSeries.lo = N3.frac (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a0b23c737d73372 : q11EdgeS003G001082P04AtanSeries.hi = N3.frac (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanSeries_exact : atser q11EdgeS003G001082P04AtanRatio = q11EdgeS003G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P04AtanRatio q11EdgeS003G001082P04AtanDown q11EdgeS003G001082P04AtanUp q11EdgeS003G001082P04AtanH0 q11EdgeS003G001082P04AtanP6 q11EdgeS003G001082P04AtanSeries
    q11EdgeS003G001082P04AtanDown_exact q11EdgeS003G001082P04AtanUp_exact q11EdgeS003G001082P04AtanH0_exact q11EdgeS003G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04AtanDown = N3.frac (-31994654359) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G001082P04AtanUp = N3.frac (-127978617435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P04AtanH0 = N3.frac (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5743838fa0940f3d
  have hBridge7 : q11EdgeS003G001082P04AtanP6 = N3.frac (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e5f2c72ca182b56f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31994654359 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31994654358 rfl
  have hBridge11 : q11EdgeS003G001082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-31994654359 : Int) * (8494772197433687975108887264925361667941024017335723414008976317419444118874686794146864801839233373879731734034105173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-271787300315333753586263443430383810498840794631174094694440655799251785409310912013110723618349299282819435666064911727988899107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) = N3.frac (-271787300315333753586263443430383810498840794631174094694440655799251785409310912013110723618349299282819435666064911727988899107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G001082P04AtanDown) = N3.frac (31994654359) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31994654359) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31994654359 : Int) * (1150612462706718764062111397479031897682017751531726667196833303219969735035395557474669327533546546170205358631125956702461281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) = N3.frac (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat)) = N3.frac (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-271787300315333753586263443430383810498840794631174094694440655799251785409310912013110723618349299282819435666064911727988899107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) - (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat))) = N3.frac (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-271787300315333753586263443430383810498840794631174094694440655799251785409310912013110723618349299282819435666064911727988899107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (36813448045459244443186924970096089516272011249959937539425704955863173418898293492246164032254783722153955633452512363688448090175373879 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-266963681395454245478376351007736538336264173206847693287217218208255531026841912163108546737616769580029873305587944087292136559202548914709884431959441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) + (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat))) = N3.frac (-266963681395454245478376351007736538336264173206847693287217218208255531026841912163108546737616769580029873305587944087292136559202548914709884431959441) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-127978617435 : Int) * 274877906944 - (-31994654359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G001082P04AtanUp - q11EdgeS003G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-266963681395454245478376351007736538336264173206847693287217218208255531026841912163108546737616769580029873305587944087292136559202548914709884431959441 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) + (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P04AtanUp - q11EdgeS003G001082P04AtanDown)) = N3.frac (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G001082P04AtanSeries.lo = N3.frac (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ab6c8700c68f309
  have hBridge53 : q11EdgeS003G001082P04AtanSeries.hi = N3.frac (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a0b23c737d73372
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) - (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat))) = q11EdgeS003G001082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G001082P04AtanDown * q11EdgeS003G001082P04AtanH0) + (((-q11EdgeS003G001082P04AtanDown) * q11EdgeS003G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P04AtanUp - q11EdgeS003G001082P04AtanDown)) = q11EdgeS003G001082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b35c94e8cf851b7 : q11EdgeS003G001082P04AtanShifted.lo = N3.frac (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70918408762b22bb : q11EdgeS003G001082P04AtanShifted.hi = N3.frac (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanShifted_exact : atanS q11EdgeS003G001082P04AtanReduced = q11EdgeS003G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P04AtanReduced q11EdgeS003G001082P04AtanRatio q11EdgeS003G001082P04AtanIndex q11EdgeS003G001082P04AtanSeries q11EdgeS003G001082P04AtanShifted
    q11EdgeS003G001082P04AtanIndex_exact q11EdgeS003G001082P04AtanRatio_exact q11EdgeS003G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082P04AtanSeries.lo = N3.frac (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ab6c8700c68f309
  have hBridge9 : q11EdgeS003G001082P04AtanSeries.hi = N3.frac (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a0b23c737d73372
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-266963681395709362673331383571727823726306939107195458325179440575403751162186043954901511911518035496773398956782470999831962469882909859974799772940911 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G001082P04AtanSeries.lo) = N3.frac (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-266963681393358856656879031815109703716980002694850267681318962718631228561428030772192194132418159923748178597704133029003863920161520682366783812470161 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G001082P04AtanSeries.hi) = N3.frac (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082P04AtanShifted.lo = N3.frac (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b35c94e8cf851b7
  have hBridge21 : q11EdgeS003G001082P04AtanShifted.hi = N3.frac (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70918408762b22bb
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G001082P04AtanSeries.lo) = q11EdgeS003G001082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G001082P04AtanSeries.hi) = q11EdgeS003G001082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5ea1d815c79e5a9 : q11EdgeS003G001082P04AtanPositive.lo = N3.frac (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5baedc0c2c067a39 : q11EdgeS003G001082P04AtanPositive.hi = N3.frac (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P04AtanPositive_exact : atanP q11EdgeS003G001082P04AtanMagnitude = q11EdgeS003G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P04AtanMagnitude q11EdgeS003G001082P04AtanReduced q11EdgeS003G001082P04AtanShifted q11EdgeS003G001082P04AtanPositive
    q11EdgeS003G001082P04AtanReduced_exact q11EdgeS003G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04AtanMagnitude = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26100423850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26100423849999999999 rfl
  have hInt7 : (1 : Int) * 26100423850000000000 < (201041091835722115571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174940667985722115570 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P04AtanShifted.lo = N3.frac (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b35c94e8cf851b7
  have hBridge24 : q11EdgeS003G001082P04AtanShifted.hi = N3.frac (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70918408762b22bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28366444788798738905834995536230599057981774794501135230328213006668886970595928505870224162893583225429270527542991916457832790764167694539244394116627297923277437247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P04AtanShifted.hi) = N3.frac (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28366444788574577183550663212725729266613510551230245398501723044386913082119642328465735492692744827504597110930464641892848814049525655353283201102919280067134965441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P04AtanShifted.lo) = N3.frac (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P04AtanPositive.lo = N3.frac (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5ea1d815c79e5a9
  have hBridge46 : q11EdgeS003G001082P04AtanPositive.hi = N3.frac (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5baedc0c2c067a39
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P04AtanShifted.hi) = q11EdgeS003G001082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P04AtanShifted.lo) = q11EdgeS003G001082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P04AtanValue_exact : atanI q11EdgeS003G001082P04AtanArgument = q11EdgeS003G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P04AtanArgument q11EdgeS003G001082P04AtanMagnitude q11EdgeS003G001082P04AtanPositive q11EdgeS003G001082P04AtanValue
    q11EdgeS003G001082P04AtanMagnitude_exact q11EdgeS003G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04AtanArgument = N3.frac (201041091835722115571) (26100423850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26100423850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26100423849999999999 rfl
  have hInt7 : (0 : Int) * 26100423850000000000 ≤ (201041091835722115571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201041091835722115571 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P04AtanPositive.lo = N3.frac (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5ea1d815c79e5a9
  have hBridge10 : q11EdgeS003G001082P04AtanPositive.hi = N3.frac (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5baedc0c2c067a39
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1585157256590 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190282299093398542336687247760928037339461720990875108816610663799962007466510938383878564651219781432902178459697956024313473527873835814199667400117645503177601056768 rfl
  have hInt13 : (316764907434068525394346998721121134044361200552718668071479761669710930070930830948865978013019979422370531686332258518570082678937898718134702403412458340353730496193 : Int) * 1099511627776 < ((1585157256590 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29435143795638754636100326014123800539359534222161806012218594397420601869639596550995167243303649568495327965870421051195048447866071703959459127882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P04AtanPositive.lo) = N3.frac (1585157256590) 1099511627776 := root129_rdn_cert (1585157256590 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1585157256592 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 217033277566188547890599856456749843935478076909965130390128078622584751888472173459804131638858894486196265364866963581699229032064784896237829153181535917718963748863 rfl
  have hInt17 : (316764907434292687117729918259071190320593402664864817092700357908058088533551263417257379729901570494969573762417402948142054187780382642698206206304865895800668600639 : Int) * 1099511627776 ≤ (1585157256592 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2684165322848749082187717318301993943343178303071784438701179574797857447678361475069600255664536515201241060701413493809292943675122621921297374818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G001082P04AtanPositive.hi) = N3.frac (1585157256592) 1099511627776 := root129_rup_cert (1585157256592 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P04AtanValue.lo = N3.frac (792578628295) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082P04AtanValue.hi = N3.frac (99072328537) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1585157256590 : Int) * 549755813888 = (792578628295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P04AtanPositive.lo) = q11EdgeS003G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1585157256592 : Int) * 68719476736 = (99072328537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P04AtanPositive.hi) = q11EdgeS003G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P04 : EV := ⟨⟨((-562933103375 : Rat) / 1099511627776), ((-562933101667 : Rat) / 1099511627776)⟩, ⟨((274629720223 : Rat) / 549755813888), ((1098518882981 : Rat) / 2199023255552)⟩, ⟨((792578628295 : Rat) / 549755813888), ((99072328537 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G001082P04AtU_exact : edge q11EdgeS003G001082P04U q11EdgeS003G001082Y = q11EdgeS003G001082P04 := by
  refine q11Edge082_exact q11EdgeS003G001082P04U q11EdgeS003G001082Y q11EdgeS003G001082P04LogArgument q11EdgeS003G001082P04AtanArgument q11EdgeS003G001082P04LogValue q11EdgeS003G001082P04AtanValue q11EdgeS003G001082P04
    q11EdgeS003G001082P04LogArgument_exact q11EdgeS003G001082P04AtanArgument_exact q11EdgeS003G001082P04LogValue_exact q11EdgeS003G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P04U = N3.frac (8242684765264606738411) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (8242684765264606738411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8242684765264606738411 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P04LogValue.lo = N3.frac (274629720223) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G001082P04LogValue.hi = N3.frac (1098518882981) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (274629720223 : Int) * (549755813888 : Int) = (274629720223 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) = N3.frac (274629720223) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1098518882981 : Int) * (2199023255552 : Int) = (1098518882981 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) = N3.frac (1098518882981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P04AtanValue.lo = N3.frac (792578628295) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082P04AtanValue.hi = N3.frac (99072328537) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((274629720223 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-275126093665 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-275126093665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8242684765264606738411 : Int) * (-275126093665 : Int) * (554557808749176158819065004032000 : Int) = (-453555532155851746404290987853263 : Int) * 5043673888841805445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-453555532155851746404290987853263) (554557808749176158819065004032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (792578628295 : Int) * (4332482880852938740773945344 : Int) = (1325237755392180025415234375 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.lo) = N3.frac (1325237755392180025415234375) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-453555532155851746404290987853263 : Int) * 4332482880852938740773945344 + (1325237755392180025415234375 : Int) * 554557808749176158819065004032000) * (554557808749176158819065004032000 : Int) = (-283925099465652703151140987853263 : Int) * 554557808749176158819065004032000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.lo)) = N3.frac (-283925099465652703151140987853263) (554557808749176158819065004032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1098518882981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100504372571 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1100504372571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8242684765264606738411 : Int) * (-1100504372571 : Int) * (11091156174983523176381300080640000 : Int) = (-9071110625898066453448056280524681 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9071110625898066453448056280524681) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14636766489368036286398464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (99072328537 : Int) * (14636766489368036286398464 : Int) = (4477154579033284066953125 : Int) * 1008734777768361089 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.hi) = N3.frac (4477154579033284066953125) (14636766489368036286398464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14636766489368036286398464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9071110625898066453448056280524681 : Int) * 14636766489368036286398464 + (4477154579033284066953125 : Int) * 11091156174983523176381300080640000) * (11091156174983523176381300080640000 : Int) = (-5678501972089805118873656280524681 : Int) * 11091156174983523176381300080640000 * 14636766489368036286398464 := rfl
  have hBridge77 : ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.hi)) = N3.frac (-5678501972089805118873656280524681) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554557808749176158819065004032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-562933103375 : Int) * 554557808749176158819065004032000 ≤ (-283925099465652703151140987853263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70950614572585729376802844966912 rfl
  have hInt80 : (-283925099465652703151140987853263 : Int) * 1099511627776 < ((-562933103375 : Int)+1) * 554557808749176158819065004032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483607194176590429442262159065087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.lo))) = N3.frac (-562933103375) 1099511627776 := root129_rdn_cert (-562933103375 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11091156174983523176381300080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-562933101667 : Int)-1) * 11091156174983523176381300080640000 < (-5678501972089805118873656280524681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5977903767297697944516024854380543 rfl
  have hInt84 : (-5678501972089805118873656280524681 : Int) * 1099511627776 ≤ (-562933101667 : Int) * 11091156174983523176381300080640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5113252407685825231865275226259456 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.hi))) = N3.frac (-562933101667) 1099511627776 := root129_rup_cert (-562933101667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P04.g.lo = N3.frac (-562933103375) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-562933103375 : Int) * 1099511627776 = (-562933103375 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.lo))) = q11EdgeS003G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P04.g.hi = N3.frac (-562933101667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-562933101667 : Int) * 1099511627776 = (-562933101667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P04AtanValue.hi))) = q11EdgeS003G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P04.l.lo = N3.frac (274629720223) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (274629720223 : Int) * 549755813888 = (274629720223 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.lo) = q11EdgeS003G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P04.l.hi = N3.frac (1098518882981) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1098518882981 : Int) * 2199023255552 = (1098518882981 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P04LogValue.hi) = q11EdgeS003G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P04.a.lo = N3.frac (792578628295) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (792578628295 : Int) * 549755813888 = (792578628295 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082P04AtanValue.lo = q11EdgeS003G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P04.a.hi = N3.frac (99072328537) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99072328537 : Int) * 68719476736 = (99072328537 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G001082P04AtanValue.hi = q11EdgeS003G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P04_exact : edge (q11EdgeS003G001082X - pinnedEdge 4) q11EdgeS003G001082Y = q11EdgeS003G001082P04 := by
  rw [q11EdgeS003G001082P04U_exact]
  exact q11EdgeS003G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
