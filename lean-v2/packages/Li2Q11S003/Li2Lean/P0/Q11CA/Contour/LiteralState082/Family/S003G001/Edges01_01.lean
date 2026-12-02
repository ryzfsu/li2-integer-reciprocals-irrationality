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
def q11EdgeS003G001082P01U : Rat := ((5067031236790141890143 : Rat) / 2521836944420902722500)
def q11EdgeS003G001082P01LogArgument : Rat := ((25961093355201174890733272220054752680560449 : Rat) / 6359661574246155207038519181807912006250000)
def q11EdgeS003G001082P01AtanArgument : Rat := ((5067031236790141890143 : Rat) / 535058688925000000000)
theorem q11EdgeS003G001082P01U_exact : q11EdgeS003G001082X - pinnedEdge 1 = q11EdgeS003G001082P01U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (12 : Int) * 5043673888841805445000) * (2521836944420902722500 : Int) = (5067031236790141890143 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 1) = N3.frac (5067031236790141890143) (2521836944420902722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P01U = N3.frac (5067031236790141890143) (2521836944420902722500) := rfl
  have hInt9 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5067031236790141890143 : Int) * 2521836944420902722500 = (5067031236790141890143 : Int) * 2521836944420902722500 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 1) = q11EdgeS003G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P01LogArgument_exact : q11EdgeS003G001082P01U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P01LogArgument := by
  have hBridge1 : q11EdgeS003G001082P01U = N3.frac (5067031236790141890143) (2521836944420902722500) := rfl
  have hInt2 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067031236790141890143 : Int) * (5067031236790141890143 : Int) * (6359661574246155207038519181807912006250000 : Int) = (25674805554607034973077647220054752680560449 : Int) * 2521836944420902722500 * 2521836944420902722500 := rfl
  have hBridge6 : (q11EdgeS003G001082P01U * q11EdgeS003G001082P01U) = N3.frac (25674805554607034973077647220054752680560449) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01U ^ 2) = (q11EdgeS003G001082P01U * q11EdgeS003G001082P01U) := pow_two q11EdgeS003G001082P01U
  have hBridge8 : (q11EdgeS003G001082P01U ^ 2) = N3.frac (25674805554607034973077647220054752680560449) (6359661574246155207038519181807912006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25674805554607034973077647220054752680560449 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 6359661574246155207038519181807912006250000) * (6359661574246155207038519181807912006250000 : Int) = (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P01U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P01LogArgument = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := rfl
  have hInt23 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 = (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P01U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P01AtanArgument_exact : q11EdgeS003G001082P01U / q11EdgeS003G001082Y = q11EdgeS003G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P01U = N3.frac (5067031236790141890143) (2521836944420902722500) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067031236790141890143 : Int) * 1008734777768361089 * (535058688925000000000 : Int) = (5067031236790141890143 : Int) * 2521836944420902722500 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P01U / q11EdgeS003G001082Y) = N3.frac (5067031236790141890143) (535058688925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P01AtanArgument = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hInt10 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5067031236790141890143 : Int) * 535058688925000000000 = (5067031236790141890143 : Int) * 535058688925000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P01U / q11EdgeS003G001082Y) = q11EdgeS003G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P01LogK : Int := 2
def q11EdgeS003G001082P01LogDown : Rat := ((1122092884997 : Rat) / 1099511627776)
def q11EdgeS003G001082P01LogUp : Rat := ((561046442499 : Rat) / 549755813888)
def q11EdgeS003G001082P01LogY : Rat := ((22581257221 : Rat) / 2221604512773)
theorem q11EdgeS003G001082P01LogK_exact : logRed q11EdgeS003G001082P01LogArgument = q11EdgeS003G001082P01LogK := by
  have hBridge1 : q11EdgeS003G001082P01LogArgument = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := rfl
  have hInt2 : (6359661574246155207038519181807912006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1331173571563226837507063282729007738387951 : Int) * 25961093355201174890733272220054752680560449 + (5434050375145305509650835035902104696948875 : Int) * 6359661574246155207038519181807912006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P01LogArgument.num = (25961093355201174890733272220054752680560449 : Int) ∧ q11EdgeS003G001082P01LogArgument.den = (6359661574246155207038519181807912006250000 : Nat) := N3.canonical hInt2 (-1331173571563226837507063282729007738387951) (5434050375145305509650835035902104696948875) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25961093355201174890733272220054752680560449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25961093355201174890733272220054752680560449 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25961093355201174890733272220054752680560449 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6359661574246155207038519181807912006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6359661574246155207038519181807912006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6359661574246155207038519181807912006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25961093355201174890733272220054752680560449 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P01LogArgument / pow2z (2 : Int)) = N3.frac (25961093355201174890733272220054752680560449) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25961093355201174890733272220054752680560449 : Int) * 3 ≤ (4 : Int) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23871305122334958640416490248762334058318653 rfl
  have hBridge42 : (q11EdgeS003G001082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt45 : (2 : Int) * 25438646296984620828154076727231648025000000 ≤ (25961093355201174890733272220054752680560449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27005987471634283015891663205700961991681347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25961093355201174890733272220054752680560449 : Int) - (Nat.log2 6359661574246155207038519181807912006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G001082P01LogDown_exact : rdn (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK) = q11EdgeS003G001082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogArgument = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := rfl
  have hInt10 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25961093355201174890733272220054752680560449 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK) = N3.frac (25961093355201174890733272220054752680560449) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25438646296984620828154076727231648025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122092884997 : Int) * 25438646296984620828154076727231648025000000 ≤ (25961093355201174890733272220054752680560449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20217113254255760029066626153011451030431424 rfl
  have hInt18 : (25961093355201174890733272220054752680560449 : Int) * 1099511627776 < ((1122092884997 : Int)+1) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5221533042728860799087450574220196994568575 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK)) = N3.frac (1122092884997) 1099511627776 := root129_rdn_cert (1122092884997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P01LogDown = N3.frac (1122092884997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122092884997 : Int) * 1099511627776 = (1122092884997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK)) = q11EdgeS003G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P01LogUp_exact : rup (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK) = q11EdgeS003G001082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogArgument = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := rfl
  have hInt10 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25961093355201174890733272220054752680560449 : Int) * 1 * (25438646296984620828154076727231648025000000 : Int) = (25961093355201174890733272220054752680560449 : Int) * 6359661574246155207038519181807912006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK) = N3.frac (25961093355201174890733272220054752680560449) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25438646296984620828154076727231648025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122092884998 : Int)-1) * 25438646296984620828154076727231648025000000 < (25961093355201174890733272220054752680560449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20217113254255760029066626153011451030431423 rfl
  have hInt18 : (25961093355201174890733272220054752680560449 : Int) * 1099511627776 ≤ (1122092884998 : Int) * 25438646296984620828154076727231648025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5221533042728860799087450574220196994568576 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK)) = N3.frac (1122092884998) 1099511627776 := root129_rup_cert (1122092884998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P01LogUp = N3.frac (561046442499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122092884998 : Int) * 549755813888 = (561046442499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P01LogArgument / pow2z q11EdgeS003G001082P01LogK)) = q11EdgeS003G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P01LogY_exact : logCoordinate q11EdgeS003G001082P01LogDown = q11EdgeS003G001082P01LogY := by
  have hBridge1 : q11EdgeS003G001082P01LogDown = N3.frac (1122092884997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1122092884997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (22581257221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P01LogDown - (1 : Rat)) = N3.frac (22581257221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1122092884997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2221604512773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P01LogDown + (1 : Rat)) = N3.frac (2221604512773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22581257221 : Int) * 1099511627776 * (2221604512773 : Int) = (22581257221 : Int) * 1099511627776 * (2221604512773 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P01LogDown - (1 : Rat)) / (q11EdgeS003G001082P01LogDown + (1 : Rat))) = N3.frac (22581257221) (2221604512773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P01LogDown = ((q11EdgeS003G001082P01LogDown - (1 : Rat)) / (q11EdgeS003G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P01LogDown = N3.frac (22581257221) (2221604512773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt23 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22581257221 : Int) * 2221604512773 = (22581257221 : Int) * 2221604512773 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P01LogDown = q11EdgeS003G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P01LogH0 : Rat := ((125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892 : Rat) / 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985)
def q11EdgeS003G001082P01LogH1 : Rat := ((8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227 : Rat) / 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465)
def q11EdgeS003G001082P01LogH2 : Rat := ((1028681098692932780369721703793000808894496708426671873928644245236150813792 : Rat) / 5143025926579958765098455276030114333221563980304653368910703447371869523585)
def q11EdgeS003G001082P01LogH3 : Rat := ((29775020636365578199018824141873745769812945131215 : Rat) / 208408396175469904723059672315276966092480572997973)
def q11EdgeS003G001082P01LogH4 : Rat := ((670313357302544130906548 : Rat) / 6032310302545216213516091)
def q11EdgeS003G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P01LogP1 : Rat := ((509913177680964642841 : Rat) / 4935526611173358720149529)
def q11EdgeS003G001082P01LogP2 : Rat := ((260011448772699018375162076513570692551281 : Rat) / 24359422929600378474123857803084320712108118921841)
def q11EdgeS003G001082P01LogP3 : Rat := ((132583264077118310672532227164385455031465511272525085242029321 : Rat) / 120226580101869165937366486972132542854530067072056832000509950717783962889)
def q11EdgeS003G001082P01LogP4 : Rat := ((67605953492877885868872770495899675207743233399659757328463489086314393616814740961 : Rat) / 593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281)
def q11EdgeS003G001082P01LogP5 : Rat := ((34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201 : Rat) / 2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649)
def q11EdgeS003G001082P01LogP6 : Rat := ((17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041 : Rat) / 14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321)
theorem q11EdgeS003G001082P01LogH6_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 6 0 = q11EdgeS003G001082P01LogH6 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P01LogH5_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 5 1 = q11EdgeS003G001082P01LogH5 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4935526611173358720149529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH6)) = q11EdgeS003G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 5 0 q11EdgeS003G001082P01LogH6 q11EdgeS003G001082P01LogH5 q11EdgeS003G001082P01LogH6_exact hBridge32
theorem q11EdgeS003G001082P01LogH4_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 4 2 = q11EdgeS003G001082P01LogH4 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH4 = N3.frac (670313357302544130906548) (6032310302545216213516091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54290792722906945921644819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (1 : Int) * (54290792722906945921644819 : Int) = (509913177680964642841 : Int) * 4935526611173358720149529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH5) = N3.frac (509913177680964642841) (54290792722906945921644819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54290792722906945921644819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6032310302545216213516091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54290792722906945921644819 + (509913177680964642841 : Int) * 9) * (6032310302545216213516091 : Int) = (670313357302544130906548 : Int) * 9 * 54290792722906945921644819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH5)) = N3.frac (670313357302544130906548) (6032310302545216213516091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6032310302545216213516091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6032310302545216213516091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670313357302544130906548 : Int) * 6032310302545216213516091 = (670313357302544130906548 : Int) * 6032310302545216213516091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH5)) = q11EdgeS003G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 4 1 q11EdgeS003G001082P01LogH5 q11EdgeS003G001082P01LogH4 q11EdgeS003G001082P01LogH5_exact hBridge32
theorem q11EdgeS003G001082P01LogH3_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 3 3 = q11EdgeS003G001082P01LogH3 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH3 = N3.frac (29775020636365578199018824141873745769812945131215) (208408396175469904723059672315276966092480572997973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH4 = N3.frac (670313357302544130906548) (6032310302545216213516091) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6032310302545216213516091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29772628025067129246151381759325280870354367571139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (670313357302544130906548 : Int) * (29772628025067129246151381759325280870354367571139 : Int) = (341801614064136123920340364066414208368222868 : Int) * 4935526611173358720149529 * 6032310302545216213516091 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH4) = N3.frac (341801614064136123920340364066414208368222868) (29772628025067129246151381759325280870354367571139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29772628025067129246151381759325280870354367571139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208408396175469904723059672315276966092480572997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29772628025067129246151381759325280870354367571139 + (341801614064136123920340364066414208368222868 : Int) * 7) * (208408396175469904723059672315276966092480572997973 : Int) = (29775020636365578199018824141873745769812945131215 : Int) * 7 * 29772628025067129246151381759325280870354367571139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH4)) = N3.frac (29775020636365578199018824141873745769812945131215) (208408396175469904723059672315276966092480572997973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208408396175469904723059672315276966092480572997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208408396175469904723059672315276966092480572997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29775020636365578199018824141873745769812945131215 : Int) * 208408396175469904723059672315276966092480572997973 = (29775020636365578199018824141873745769812945131215 : Int) * 208408396175469904723059672315276966092480572997973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH4)) = q11EdgeS003G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 3 2 q11EdgeS003G001082P01LogH4 q11EdgeS003G001082P01LogH3 q11EdgeS003G001082P01LogH4_exact hBridge32
theorem q11EdgeS003G001082P01LogH2_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 2 4 = q11EdgeS003G001082P01LogH2 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH2 = N3.frac (1028681098692932780369721703793000808894496708426671873928644245236150813792) (5143025926579958765098455276030114333221563980304653368910703447371869523585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH3 = N3.frac (29775020636365578199018824141873745769812945131215) (208408396175469904723059672315276966092480572997973) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208408396175469904723059672315276966092480572997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1028605185315991753019691055206022866644312796060930673782140689474373904717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (29775020636365578199018824141873745769812945131215 : Int) * (1028605185315991753019691055206022866644312796060930673782140689474373904717 : Int) = (15182675388205470006129717395588450036782473148240029300711152355381815 : Int) * 4935526611173358720149529 * 208408396175469904723059672315276966092480572997973 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH3) = N3.frac (15182675388205470006129717395588450036782473148240029300711152355381815) (1028605185315991753019691055206022866644312796060930673782140689474373904717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1028605185315991753019691055206022866644312796060930673782140689474373904717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5143025926579958765098455276030114333221563980304653368910703447371869523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1028605185315991753019691055206022866644312796060930673782140689474373904717 + (15182675388205470006129717395588450036782473148240029300711152355381815 : Int) * 5) * (5143025926579958765098455276030114333221563980304653368910703447371869523585 : Int) = (1028681098692932780369721703793000808894496708426671873928644245236150813792 : Int) * 5 * 1028605185315991753019691055206022866644312796060930673782140689474373904717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH3)) = N3.frac (1028681098692932780369721703793000808894496708426671873928644245236150813792) (5143025926579958765098455276030114333221563980304653368910703447371869523585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5143025926579958765098455276030114333221563980304653368910703447371869523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5143025926579958765098455276030114333221563980304653368910703447371869523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1028681098692932780369721703793000808894496708426671873928644245236150813792 : Int) * 5143025926579958765098455276030114333221563980304653368910703447371869523585 = (1028681098692932780369721703793000808894496708426671873928644245236150813792 : Int) * 5143025926579958765098455276030114333221563980304653368910703447371869523585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH3)) = q11EdgeS003G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 2 3 q11EdgeS003G001082P01LogH3 q11EdgeS003G001082P01LogH2 q11EdgeS003G001082P01LogH3_exact hBridge32
theorem q11EdgeS003G001082P01LogH1_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 1 5 = q11EdgeS003G001082P01LogH1 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH1 = N3.frac (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227) (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH2 = N3.frac (1028681098692932780369721703793000808894496708426671873928644245236150813792) (5143025926579958765098455276030114333221563980304653368910703447371869523585) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5143025926579958765098455276030114333221563980304653368910703447371869523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (1028681098692932780369721703793000808894496708426671873928644245236150813792 : Int) * (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) = (524538047854859358454488471302230628780929465234351973875717186059252184688399591799480776863072 : Int) * 4935526611173358720149529 * 5143025926579958765098455276030114333221563980304653368910703447371869523585 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH2) = N3.frac (524538047854859358454488471302230628780929465234351973875717186059252184688399591799480776863072) (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 + (524538047854859358454488471302230628780929465234351973875717186059252184688399591799480776863072 : Int) * 3) * (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) = (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227 : Int) * 3 * 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH2)) = N3.frac (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227) (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227 : Int) * 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 = (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227 : Int) * 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH2)) = q11EdgeS003G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 1 4 q11EdgeS003G001082P01LogH2 q11EdgeS003G001082P01LogH1 q11EdgeS003G001082P01LogH2_exact hBridge32
theorem q11EdgeS003G001082P01LogH0_exact : hsum (q11EdgeS003G001082P01LogY ^ 2) 0 6 = q11EdgeS003G001082P01LogH0 := by
  have hBridge1 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt2 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge6 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge8 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P01LogH0 = N3.frac (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892) (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P01LogH1 = N3.frac (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227) (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465) := rfl
  have hInt19 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (509913177680964642841 : Int) * (8461704978911157224943078222733236651896709131152950139822403752426833220187849353202724043840910227 : Int) * (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) = (4314734874395428090107376277466778283160157572389883657438268231684332169796563471258888887980811654403769837553399234907 : Int) * 4935526611173358720149529 * 25383541322589907096753871202785803263803784605063147363545584105722321904009482860832773689192141465 := rfl
  have hBridge23 : ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH1) = N3.frac (4314734874395428090107376277466778283160157572389883657438268231684332169796563471258888887980811654403769837553399234907) (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 + (4314734874395428090107376277466778283160157572389883657438268231684332169796563471258888887980811654403769837553399234907 : Int) * 1) * (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) = (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892 : Int) * 1 * 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH1)) = N3.frac (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892) (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892 : Int) * 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 = (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892 : Int) * 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P01LogY ^ 2) * q11EdgeS003G001082P01LogH1)) = q11EdgeS003G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 0 5 q11EdgeS003G001082P01LogH1 q11EdgeS003G001082P01LogH0 q11EdgeS003G001082P01LogH1_exact hBridge32
theorem q11EdgeS003G001082P01LogP0_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P01LogP0 := by
  have hBridge1 : q11EdgeS003G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P01LogP1_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P01LogP1 := by
  have hBridge1 : q11EdgeS003G001082P01LogP1 = N3.frac (509913177680964642841) (4935526611173358720149529) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (509913177680964642841 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 1 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP0 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (509913177680964642841 : Int) * 4935526611173358720149529 = (509913177680964642841 : Int) * 4935526611173358720149529 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP0 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 0 q11EdgeS003G001082P01LogP0 q11EdgeS003G001082P01LogP1 q11EdgeS003G001082P01LogP0_exact hBridge19
theorem q11EdgeS003G001082P01LogP2_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P01LogP2 := by
  have hBridge1 : q11EdgeS003G001082P01LogP2 = N3.frac (260011448772699018375162076513570692551281) (24359422929600378474123857803084320712108118921841) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP1 = N3.frac (509913177680964642841) (4935526611173358720149529) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24359422929600378474123857803084320712108118921841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (509913177680964642841 : Int) * (509913177680964642841 : Int) * (24359422929600378474123857803084320712108118921841 : Int) = (260011448772699018375162076513570692551281 : Int) * 4935526611173358720149529 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP1 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (260011448772699018375162076513570692551281) (24359422929600378474123857803084320712108118921841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24359422929600378474123857803084320712108118921841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24359422929600378474123857803084320712108118921841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260011448772699018375162076513570692551281 : Int) * 24359422929600378474123857803084320712108118921841 = (260011448772699018375162076513570692551281 : Int) * 24359422929600378474123857803084320712108118921841 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP1 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 1 q11EdgeS003G001082P01LogP1 q11EdgeS003G001082P01LogP2 q11EdgeS003G001082P01LogP1_exact hBridge19
theorem q11EdgeS003G001082P01LogP3_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P01LogP3 := by
  have hBridge1 : q11EdgeS003G001082P01LogP3 = N3.frac (132583264077118310672532227164385455031465511272525085242029321) (120226580101869165937366486972132542854530067072056832000509950717783962889) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP2 = N3.frac (260011448772699018375162076513570692551281) (24359422929600378474123857803084320712108118921841) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (24359422929600378474123857803084320712108118921841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120226580101869165937366486972132542854530067072056832000509950717783962889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260011448772699018375162076513570692551281 : Int) * (509913177680964642841 : Int) * (120226580101869165937366486972132542854530067072056832000509950717783962889 : Int) = (132583264077118310672532227164385455031465511272525085242029321 : Int) * 24359422929600378474123857803084320712108118921841 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP2 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (132583264077118310672532227164385455031465511272525085242029321) (120226580101869165937366486972132542854530067072056832000509950717783962889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120226580101869165937366486972132542854530067072056832000509950717783962889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120226580101869165937366486972132542854530067072056832000509950717783962889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132583264077118310672532227164385455031465511272525085242029321 : Int) * 120226580101869165937366486972132542854530067072056832000509950717783962889 = (132583264077118310672532227164385455031465511272525085242029321 : Int) * 120226580101869165937366486972132542854530067072056832000509950717783962889 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP2 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 2 q11EdgeS003G001082P01LogP2 q11EdgeS003G001082P01LogP3 q11EdgeS003G001082P01LogP2_exact hBridge19
theorem q11EdgeS003G001082P01LogP4_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P01LogP4 := by
  have hBridge1 : q11EdgeS003G001082P01LogP4 = N3.frac (67605953492877885868872770495899675207743233399659757328463489086314393616814740961) (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP3 = N3.frac (132583264077118310672532227164385455031465511272525085242029321) (120226580101869165937366486972132542854530067072056832000509950717783962889) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (120226580101869165937366486972132542854530067072056832000509950717783962889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132583264077118310672532227164385455031465511272525085242029321 : Int) * (509913177680964642841 : Int) * (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 : Int) = (67605953492877885868872770495899675207743233399659757328463489086314393616814740961 : Int) * 120226580101869165937366486972132542854530067072056832000509950717783962889 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP3 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (67605953492877885868872770495899675207743233399659757328463489086314393616814740961) (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67605953492877885868872770495899675207743233399659757328463489086314393616814740961 : Int) * 593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 = (67605953492877885868872770495899675207743233399659757328463489086314393616814740961 : Int) * 593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP3 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 3 q11EdgeS003G001082P01LogP3 q11EdgeS003G001082P01LogP4 q11EdgeS003G001082P01LogP3_exact hBridge19
theorem q11EdgeS003G001082P01LogP5_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P01LogP5 := by
  have hBridge1 : q11EdgeS003G001082P01LogP5 = N3.frac (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201) (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP4 = N3.frac (67605953492877885868872770495899675207743233399659757328463489086314393616814740961) (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67605953492877885868872770495899675207743233399659757328463489086314393616814740961 : Int) * (509913177680964642841 : Int) * (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 : Int) = (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201 : Int) * 593381485463140685378661924220966829543465094663813834472494173900002330223598300642844060266829281 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP4 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201) (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201 : Int) * 2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 = (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201 : Int) * 2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP4 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 4 q11EdgeS003G001082P01LogP4 q11EdgeS003G001082P01LogP5 q11EdgeS003G001082P01LogP4_exact hBridge19
theorem q11EdgeS003G001082P01LogP6_exact : (q11EdgeS003G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P01LogP6 := by
  have hBridge1 : q11EdgeS003G001082P01LogP6 = N3.frac (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041) (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321) := rfl
  have hBridge2 : q11EdgeS003G001082P01LogP5 = N3.frac (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201) (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649) := rfl
  have hBridge3 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hInt4 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge8 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge10 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge9.trans hBridge8
  have hInt11 : (2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34473166575704873630643165800280175978458971925881790988039659108605271838949307654167283387571298110201 : Int) * (509913177680964642841 : Int) * (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 : Int) = (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041 : Int) * 2928650112080908367203480955102032741399742701461837521019346531628352037830178386290809029799846730713780903100319035558649 * 4935526611173358720149529 := rfl
  have hBridge15 : (q11EdgeS003G001082P01LogP5 * (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041) (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041 : Int) * 14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 = (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041 : Int) * 14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 := rfl
  have hBridge19 : (q11EdgeS003G001082P01LogP5 * (q11EdgeS003G001082P01LogY ^ 2)) = q11EdgeS003G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01LogY ^ 2) 5 q11EdgeS003G001082P01LogP5 q11EdgeS003G001082P01LogP6 q11EdgeS003G001082P01LogP5_exact hBridge19
def q11EdgeS003G001082P01LogPositive : QI := ⟨((193324908983 : Rat) / 137438953472), ((773299635933 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P01LogPositive_exact : logPos q11EdgeS003G001082P01LogArgument q11EdgeS003G001082P01LogK = q11EdgeS003G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P01LogArgument q11EdgeS003G001082P01LogK q11EdgeS003G001082P01LogDown q11EdgeS003G001082P01LogUp q11EdgeS003G001082P01LogY q11EdgeS003G001082P01LogH0 q11EdgeS003G001082P01LogP6 q11EdgeS003G001082P01LogPositive
    q11EdgeS003G001082P01LogDown_exact q11EdgeS003G001082P01LogUp_exact q11EdgeS003G001082P01LogY_exact q11EdgeS003G001082P01LogH0_exact q11EdgeS003G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01LogDown = N3.frac (1122092884997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P01LogUp = N3.frac (561046442499) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082P01LogY = N3.frac (22581257221) (2221604512773) := rfl
  have hBridge7 : q11EdgeS003G001082P01LogH0 = N3.frac (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892) (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985) := rfl
  have hBridge8 : q11EdgeS003G001082P01LogP6 = N3.frac (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041) (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1122092884997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122092884996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2221604512773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221604512772 rfl
  have hInt15 : (0 : Int) * 2221604512773 ≤ (22581257221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22581257221 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22581257221 : Int) * (125285458418335475580683459344531089604827709053439883838373928787888965950460760865911422941436979847743920180240089920354892 : Int) * (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) = (2829103162595333196756777534438952593998013741523876451814682476339657489715065184580516532042708861303298878128894152027703219857675132 : Int) * 2221604512773 * 125281143683461080152593351968253622826544548895867493954716490519657281618290964302440164052548999036089516410402536521119985 := rfl
  have hBridge21 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0) = N3.frac (2829103162595333196756777534438952593998013741523876451814682476339657489715065184580516532042708861303298878128894152027703219857675132) (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2829103162595333196756777534438952593998013741523876451814682476339657489715065184580516532042708861303298878128894152027703219857675132 : Int) * (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) = (5658206325190666393513555068877905187996027483047752903629364952679314979430130369161033064085417722606597756257788304055406439715350264 : Int) * 1 * 278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) = N3.frac (5658206325190666393513555068877905187996027483047752903629364952679314979430130369161033064085417722606597756257788304055406439715350264) (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32112028168305142465716396312058331839139276662291540221698362817411896329065998750092786563430939337407177626243827074438310811055629740291165700356858252298133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22581257221 : Int) * (17578321913342890692207949486272574375600433911784134096241411302221741169982055175346687321040054610671409614612762223721041 : Int) * (32112028168305142465716396312058331839139276662291540221698362817411896329065998750092786563430939337407177626243827074438310811055629740291165700356858252298133 : Int) = (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 2221604512773 * 14454430562991162866581460839322810400532146660800529942792785060581058757426956616930812705579984488253438340524904028108383674964308480637329226321 := rfl
  have hBridge31 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) = N3.frac (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061) (32112028168305142465716396312058331839139276662291540221698362817411896329065998750092786563430939337407177626243827074438310811055629740291165700356858252298133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2221604512773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22581257221 : Int) * (22581257221 : Int) * (4935526611173358720149529 : Int) = (509913177680964642841 : Int) * 2221604512773 * 2221604512773 := rfl
  have hBridge36 : (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) = N3.frac (509913177680964642841) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082P01LogY ^ 2) = (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogY) := pow_two q11EdgeS003G001082P01LogY
  have hBridge38 : (q11EdgeS003G001082P01LogY ^ 2) = N3.frac (509913177680964642841) (4935526611173358720149529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4935526611173358720149529 - (509913177680964642841 : Int) * 1) * (4935526611173358720149529 : Int) = (4935016697995677755506688 : Int) * 1 * 4935526611173358720149529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2)) = N3.frac (4935016697995677755506688) (4935526611173358720149529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32112028168305142465716396312058331839139276662291540221698362817411896329065998750092786563430939337407177626243827074438310811055629740291165700356858252298133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4935526611173358720149529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32108710519021677589619717794699780222605278069347396723016180974395712413642638578956978286328957853024124896144720792062598097364680643978776667254709368651776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4935016697995677755506688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 4935526611173358720149529 * (32108710519021677589619717794699780222605278069347396723016180974395712413642638578956978286328957853024124896144720792062598097364680643978776667254709368651776 : Int) = (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 32112028168305142465716396312058331839139276662291540221698362817411896329065998750092786563430939337407177626243827074438310811055629740291165700356858252298133 * (4935016697995677755506688 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))) = N3.frac (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061) (32108710519021677589619717794699780222605278069347396723016180974395712413642638578956978286328957853024124896144720792062598097364680643978776667254709368651776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32108710519021677589619717794699780222605278069347396723016180974395712413642638578956978286328957853024124896144720792062598097364680643978776667254709368651776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * (16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 : Int) = (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 1 * 32108710519021677589619717794699780222605278069347396723016180974395712413642638578956978286328957853024124896144720792062598097364680643978776667254709368651776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2)))) = N3.frac (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061) (16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G001082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G001082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((561046442499 : Int) * 1099511627776 - (1122092884997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122092884997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1122092884997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1122092884997 : Int) = (1 : Int) * 1099511627776 * (1122092884997 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) / q11EdgeS003G001082P01LogDown) = N3.frac (1) (1122092884997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5658206325190666393513555068877905187996027483047752903629364952679314979430130369161033064085417722606597756257788304055406439715350264 : Int) * 16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 - (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405) * (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) = (17950720304263307486532249026836853971918106856351159465864844051273136692992139133431186106076528149557812714275870210987447969230854268992772510964685632003837 : Int) * 278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 * 16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) = N3.frac (17950720304263307486532249026836853971918106856351159465864844051273136692992139133431186106076528149557812714275870210987447969230854268992772510964685632003837) (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17950720304263307486532249026836853971918106856351159465864844051273136692992139133431186106076528149557812714275870210987447969230854268992772510964685632003837 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) * (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Int) = (118449605896607082267122667421164208597459665346168925471997509941772122646113459604115423741030207876237564854877921526751567751251705062578847573664328947641743127579632643181 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogK : Rat) * L2.lo)) = N3.frac (118449605896607082267122667421164208597459665346168925471997509941772122646113459604115423741030207876237564854877921526751567751251705062578847573664328947641743127579632643181) (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5658206325190666393513555068877905187996027483047752903629364952679314979430130369161033064085417722606597756257788304055406439715350264 : Int) * 16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 + (396940608638736686692434447770495810493286864481208755053983677927525706137850271868717804246664878407458112018223264083156774570887061 : Int) * 278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405) * (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) = (17950720304263307486532292690303804232953643024140414220403998312828229625955195071635758133904203313087718273234337344124072789623176273551821658209888429580547 : Int) * 278325154172539759510710454191830990303257613640982779020436451846271688708544946714070916474949308172280496748145515056806102700198068405 * 16054355259510838794809858897349890111302639034673698361508090487197856206821319289478489143164478926512062448072360396031299048682340321989388333627354684325888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) = N3.frac (17950720304263307486532292690303804232953643024140414220403998312828229625955195071635758133904203313087718273234337344124072789623176273551821658209888429580547) (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122092884997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17950720304263307486532292690303804232953643024140414220403998312828229625955195071635758133904203313087718273234337344124072789623176273551821658209888429580547 : Int) * 1122092884997 + (1 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) * (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) = (17950720305050220540771520731463034935568535416252400407789358454778600389799520850126640854595182073759673944034423828636787689544549175205406990777412119339267 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 * 1122092884997 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) / q11EdgeS003G001082P01LogDown)) = N3.frac (17950720305050220540771520731463034935568535416252400407789358454778600389799520850126640854595182073759673944034423828636787689544549175205406990777412119339267) (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17950720305050220540771520731463034935568535416252400407789358454778600389799520850126640854595182073759673944034423828636787689544549175205406990777412119339267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840) * (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Int) = (118449605896682128144198363487369459645650689462552452164785424665866472556522745308755547006417647513044481571978698799888247075363801329304013644141603262784781182684747486099 : Int) * 882989539273096133714542239354243956121645146907053409882944976795882091375172560921316902874046340958163434643979821781721447677528717709416358349504507637923840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) / q11EdgeS003G001082P01LogDown)) + ((q11EdgeS003G001082P01LogK : Rat) * L2.hi)) = N3.frac (118449605896682128144198363487369459645650689462552452164785424665866472556522745308755547006417647513044481571978698799888247075363801329304013644141603262784781182684747486099) (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546599271864 : Int) * 84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 ≤ (118449605896607082267122667421164208597459665346168925471997509941772122646113459604115423741030207876237564854877921526751567751251705062578847573664328947641743127579632643181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70914942199812992432103102821570754451318597280292888379257036857603639115314240133178561571448419018448895388652268935887153611891097364689349469287158115143126568046696595456 rfl
  have hInt114 : (118449605896607082267122667421164208597459665346168925471997509941772122646113459604115423741030207876237564854877921526751567751251705062578847573664328947641743127579632643181 : Int) * 1099511627776 < ((1546599271864 : Int)+1) * 84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13293502326200966853112488547509212677591958264279313338400527000035873077905188970798346432744537997367167027803936602073036939631035290398727918475341468856873431953303404543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogK : Rat) * L2.lo))) = N3.frac (1546599271864) 1099511627776 := root129_rdn_cert (1546599271864 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546599271866 : Int)-1) * 84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 < (118449605896682128144198363487369459645650689462552452164785424665866472556522745308755547006417647513044481571978698799888247075363801329304013644141603262784781182684747486099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69220312135175217668462954767733933719731546034506684491256070398597618416403898836633847937770704637774547993532904383741415178968975683994691540122036773681134288235422285823 rfl
  have hInt118 : (118449605896682128144198363487369459645650689462552452164785424665866472556522745308755547006417647513044481571978698799888247075363801329304013644141603262784781182684747486099 : Int) * 1099511627776 ≤ (1546599271866 : Int) * 84208444526013959285215591369079967128910555544572201717657563857639512193219429103976908004192957015816062416456205537960190551522132655088077387762499584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14988132390838741616752636601346033409179009510065517226401493459041893776815530267343060066422252378041514422923301154218775372553156971093385847640462810318865711764577714176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) / q11EdgeS003G001082P01LogDown)) + ((q11EdgeS003G001082P01LogK : Rat) * L2.hi))) = N3.frac (1546599271866) 1099511627776 := root129_rup_cert (1546599271866 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082P01LogPositive.lo = N3.frac (193324908983) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G001082P01LogPositive.hi = N3.frac (773299635933) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546599271864 : Int) * 137438953472 = (193324908983 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogK : Rat) * L2.lo))) = q11EdgeS003G001082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546599271866 : Int) * 549755813888 = (773299635933 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P01LogY * q11EdgeS003G001082P01LogP6) / ((1 : Rat) - (q11EdgeS003G001082P01LogY ^ 2))))) + ((q11EdgeS003G001082P01LogUp - q11EdgeS003G001082P01LogDown) / q11EdgeS003G001082P01LogDown)) + ((q11EdgeS003G001082P01LogK : Rat) * L2.hi))) = q11EdgeS003G001082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082P01LogValue : QI := ⟨((193324908983 : Rat) / 137438953472), ((773299635933 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P01LogValue_exact : logI q11EdgeS003G001082P01LogArgument = q11EdgeS003G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P01LogArgument q11EdgeS003G001082P01LogK q11EdgeS003G001082P01LogPositive q11EdgeS003G001082P01LogValue q11EdgeS003G001082P01LogK_exact q11EdgeS003G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01LogArgument = N3.frac (25961093355201174890733272220054752680560449) (6359661574246155207038519181807912006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6359661574246155207038519181807912006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6359661574246155207038519181807912006249999 rfl
  have hInt7 : (0 : Int) * 6359661574246155207038519181807912006250000 < (25961093355201174890733272220054752680560449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25961093355201174890733272220054752680560448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P01LogPositive.lo = N3.frac (193324908983) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G001082P01LogPositive.hi = N3.frac (773299635933) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G001082P01LogValue.lo = N3.frac (193324908983) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G001082P01LogValue.hi = N3.frac (773299635933) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193324908983 : Int) * 137438953472 = (193324908983 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G001082P01LogPositive.lo = q11EdgeS003G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (773299635933 : Int) * 549755813888 = (773299635933 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G001082P01LogPositive.hi = q11EdgeS003G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P01AtanMagnitude : Rat := ((5067031236790141890143 : Rat) / 535058688925000000000)
def q11EdgeS003G001082P01AtanReduced : Rat := ((535058688925000000000 : Rat) / 5067031236790141890143)
def q11EdgeS003G001082P01AtanRatio : Rat := ((535058688925000000000 : Rat) / 5067031236790141890143)
def q11EdgeS003G001082P01AtanDown : Rat := ((58052064663 : Rat) / 549755813888)
def q11EdgeS003G001082P01AtanUp : Rat := ((116104129327 : Rat) / 1099511627776)
def q11EdgeS003G001082P01AtanIndex : Nat := 0
theorem q11EdgeS003G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P01AtanArgument = q11EdgeS003G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P01AtanArgument = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt5 : (0 : Int) * 535058688925000000000 ≤ (5067031236790141890143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067031236790141890143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P01AtanMagnitude = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hInt8 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067031236790141890143 : Int) * 535058688925000000000 = (5067031236790141890143 : Int) * 535058688925000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P01AtanArgument = q11EdgeS003G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P01AtanMagnitude = q11EdgeS003G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P01AtanMagnitude = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt5 : (1 : Int) * 535058688925000000000 < (5067031236790141890143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4531972547865141890142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 535058688925000000000 * (5067031236790141890143 : Int) = (535058688925000000000 : Int) * 1 * (5067031236790141890143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P01AtanMagnitude) = N3.frac (535058688925000000000) (5067031236790141890143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P01AtanReduced = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hInt14 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (535058688925000000000 : Int) * 5067031236790141890143 = (535058688925000000000 : Int) * 5067031236790141890143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P01AtanMagnitude) = q11EdgeS003G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P01AtanIndex_exact : atIdx q11EdgeS003G001082P01AtanReduced = q11EdgeS003G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P01AtanReduced = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5067031236790141890143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5067031236790141890142 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (535058688925000000000 : Int) * 8 < (1 : Int) * 5067031236790141890143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786561725390141890142 rfl
  have hBridge13 : q11EdgeS003G001082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082P01AtanIndex]
theorem q11EdgeS003G001082P01AtanRatio_exact : (q11EdgeS003G001082P01AtanReduced - (q11EdgeS003G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P01AtanReduced * ((q11EdgeS003G001082P01AtanIndex : Rat) / 4)) = q11EdgeS003G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P01AtanReduced = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((535058688925000000000 : Int) * 1 - (0 : Int) * 5067031236790141890143) * (5067031236790141890143 : Int) = (535058688925000000000 : Int) * 5067031236790141890143 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082P01AtanReduced - ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (535058688925000000000) (5067031236790141890143) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (535058688925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5067031236790141890143 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082P01AtanReduced * ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P01AtanReduced * ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (535058688925000000000 : Int) * 1 * (5067031236790141890143 : Int) = (535058688925000000000 : Int) * 5067031236790141890143 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P01AtanReduced - ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P01AtanReduced * ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (535058688925000000000) (5067031236790141890143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P01AtanRatio = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hInt35 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5067031236790141890143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (535058688925000000000 : Int) * 5067031236790141890143 = (535058688925000000000 : Int) * 5067031236790141890143 := rfl
  have hBridge38 : ((q11EdgeS003G001082P01AtanReduced - ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P01AtanReduced * ((q11EdgeS003G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P01AtanDown_exact : rdn q11EdgeS003G001082P01AtanRatio = q11EdgeS003G001082P01AtanDown := by
  have hBridge1 : q11EdgeS003G001082P01AtanRatio = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hInt2 : 0 < (5067031236790141890143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116104129326 : Int) * 5067031236790141890143 ≤ (535058688925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454810445747043366382 rfl
  have hInt4 : (535058688925000000000 : Int) * 1099511627776 < ((116104129326 : Int)+1) * 5067031236790141890143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4612220791043098523760 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P01AtanRatio) = N3.frac (116104129326) 1099511627776 := root129_rdn_cert (116104129326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116104129326 : Int) * 549755813888 = (58052064663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P01AtanRatio) = q11EdgeS003G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P01AtanUp_exact : rup q11EdgeS003G001082P01AtanRatio = q11EdgeS003G001082P01AtanUp := by
  have hBridge1 : q11EdgeS003G001082P01AtanRatio = N3.frac (535058688925000000000) (5067031236790141890143) := rfl
  have hInt2 : 0 < (5067031236790141890143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116104129327 : Int)-1) * 5067031236790141890143 < (535058688925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454810445747043366381 rfl
  have hInt4 : (535058688925000000000 : Int) * 1099511627776 ≤ (116104129327 : Int) * 5067031236790141890143 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4612220791043098523761 rfl
  have hBridge5 : (rup q11EdgeS003G001082P01AtanRatio) = N3.frac (116104129327) 1099511627776 := root129_rup_cert (116104129327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P01AtanUp = N3.frac (116104129327) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116104129327 : Int) * 1099511627776 = (116104129327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P01AtanRatio) = q11EdgeS003G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P01AtanH0 : Rat := ((967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G001082P01AtanH1 : Rat := ((3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G001082P01AtanH2 : Rat := ((2108952574770973345819056425146013887277773009402861565139475642115164493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G001082P01AtanH3 : Rat := ((996147762337146947833569012771805689032854755815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G001082P01AtanH4 : Rat := ((3294215624035496030709863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P01AtanP1 : Rat := ((3370042211637133303569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G001082P01AtanP2 : Rat := ((11357184508216100775528752748634747508137761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G001082P01AtanP3 : Rat := ((38274191198039576408324125517149828875235166307433573377084969009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G001082P01AtanP4 : Rat := ((128985639953663794824050571995898073482633844044077754400560441381721552966918154093121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G001082P01AtanP5 : Rat := ((434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G001082P01AtanP6 : Rat := ((1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G001082P01AtanH6_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 6 0 = q11EdgeS003G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P01AtanH5_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 5 1 = q11EdgeS003G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3370042211637133303569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH6)) = q11EdgeS003G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 5 0 q11EdgeS003G001082P01AtanH6 q11EdgeS003G001082P01AtanH5 q11EdgeS003G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6395c36020792df6 : q11EdgeS003G001082P01AtanH4 = N3.frac (3294215624035496030709863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanH4_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 4 2 = q11EdgeS003G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH4 = N3.frac (3294215624035496030709863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6395c36020792df6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3370042211637133303569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3370042211637133303569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH5) = N3.frac (-3370042211637133303569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3370042211637133303569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294215624035496030709863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH5)) = N3.frac (3294215624035496030709863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294215624035496030709863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294215624035496030709863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH5)) = q11EdgeS003G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 4 1 q11EdgeS003G001082P01AtanH5 q11EdgeS003G001082P01AtanH4 q11EdgeS003G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6ad5583abc7ba98 : q11EdgeS003G001082P01AtanH3 = N3.frac (996147762337146947833569012771805689032854755815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanH3_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 3 3 = q11EdgeS003G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH3 = N3.frac (996147762337146947833569012771805689032854755815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6ad5583abc7ba98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH4 = N3.frac (3294215624035496030709863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6395c36020792df6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3370042211637133303569 : Int) * (3294215624035496030709863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1233516189692686918780615674376983854371266783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH4) = N3.frac (-1233516189692686918780615674376983854371266783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1233516189692686918780615674376983854371266783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996147762337146947833569012771805689032854755815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH4)) = N3.frac (996147762337146947833569012771805689032854755815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996147762337146947833569012771805689032854755815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996147762337146947833569012771805689032854755815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH4)) = q11EdgeS003G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 3 2 q11EdgeS003G001082P01AtanH4 q11EdgeS003G001082P01AtanH3 q11EdgeS003G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e894ea766fdd5a0d : q11EdgeS003G001082P01AtanH2 = N3.frac (2108952574770973345819056425146013887277773009402861565139475642115164493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanH2_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 2 4 = q11EdgeS003G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH2 = N3.frac (2108952574770973345819056425146013887277773009402861565139475642115164493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e894ea766fdd5a0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH3 = N3.frac (996147762337146947833569012771805689032854755815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6ad5583abc7ba98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3370042211637133303569 : Int) * (996147762337146947833569012771805689032854755815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3357060008104060142169676087061990415433710805123498770116363763003735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH3) = N3.frac (-3357060008104060142169676087061990415433710805123498770116363763003735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3357060008104060142169676087061990415433710805123498770116363763003735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2108952574770973345819056425146013887277773009402861565139475642115164493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH3)) = N3.frac (2108952574770973345819056425146013887277773009402861565139475642115164493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2108952574770973345819056425146013887277773009402861565139475642115164493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2108952574770973345819056425146013887277773009402861565139475642115164493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH3)) = q11EdgeS003G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 2 3 q11EdgeS003G001082P01AtanH3 q11EdgeS003G001082P01AtanH2 q11EdgeS003G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3aec92c08850782b : q11EdgeS003G001082P01AtanH1 = N3.frac (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanH1_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 1 5 = q11EdgeS003G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH1 = N3.frac (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3aec92c08850782b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH2 = N3.frac (2108952574770973345819056425146013887277773009402861565139475642115164493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e894ea766fdd5a0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3370042211637133303569 : Int) * (2108952574770973345819056425146013887277773009402861565139475642115164493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7107259199318997754000299252324169132785986114957382476535707105333725666731656323176938975517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH2) = N3.frac (-7107259199318997754000299252324169132785986114957382476535707105333725666731656323176938975517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7107259199318997754000299252324169132785986114957382476535707105333725666731656323176938975517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH2)) = N3.frac (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH2)) = q11EdgeS003G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 1 4 q11EdgeS003G001082P01AtanH2 q11EdgeS003G001082P01AtanH1 q11EdgeS003G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcca7abcb116755b : q11EdgeS003G001082P01AtanH0 = N3.frac (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanH0_exact : hsum (-q11EdgeS003G001082P01AtanDown ^ 2) 0 6 = q11EdgeS003G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge8 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (-3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P01AtanH0 = N3.frac (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcca7abcb116755b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P01AtanH1 = N3.frac (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3aec92c08850782b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3370042211637133303569 : Int) * (3191002475642474185339887215037080477453365639730562682373560921697883957474596483213439509130409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3584604346784577099358734776697533156548106055780597858853164152459277214084257482334680412003202133695234074868709907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH1) = N3.frac (-3584604346784577099358734776697533156548106055780597858853164152459277214084257482334680412003202133695234074868709907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3584604346784577099358734776697533156548106055780597858853164152459277214084257482334680412003202133695234074868709907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH1)) = N3.frac (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P01AtanDown ^ 2)) * q11EdgeS003G001082P01AtanH1)) = q11EdgeS003G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P01AtanDown ^ 2) 0 5 q11EdgeS003G001082P01AtanH1 q11EdgeS003G001082P01AtanH0 q11EdgeS003G001082P01AtanH1_exact hBridge33
theorem q11EdgeS003G001082P01AtanP0_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc582242df5eef07 : q11EdgeS003G001082P01AtanP1 = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP1_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP1 = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc582242df5eef07
  have hBridge2 : q11EdgeS003G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP0 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3370042211637133303569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3370042211637133303569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP0 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 0 q11EdgeS003G001082P01AtanP0 q11EdgeS003G001082P01AtanP1 q11EdgeS003G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e347c3b32a8235c : q11EdgeS003G001082P01AtanP2 = N3.frac (11357184508216100775528752748634747508137761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP2_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP2 = N3.frac (11357184508216100775528752748634747508137761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e347c3b32a8235c
  have hBridge2 : q11EdgeS003G001082P01AtanP1 = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc582242df5eef07
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3370042211637133303569 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11357184508216100775528752748634747508137761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP1 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (11357184508216100775528752748634747508137761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11357184508216100775528752748634747508137761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11357184508216100775528752748634747508137761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP1 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 1 q11EdgeS003G001082P01AtanP1 q11EdgeS003G001082P01AtanP2 q11EdgeS003G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_372a26cadb82b9b8 : q11EdgeS003G001082P01AtanP3 = N3.frac (38274191198039576408324125517149828875235166307433573377084969009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP3_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP3 = N3.frac (38274191198039576408324125517149828875235166307433573377084969009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_372a26cadb82b9b8
  have hBridge2 : q11EdgeS003G001082P01AtanP2 = N3.frac (11357184508216100775528752748634747508137761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e347c3b32a8235c
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11357184508216100775528752748634747508137761 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38274191198039576408324125517149828875235166307433573377084969009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP2 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (38274191198039576408324125517149828875235166307433573377084969009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38274191198039576408324125517149828875235166307433573377084969009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38274191198039576408324125517149828875235166307433573377084969009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP2 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 2 q11EdgeS003G001082P01AtanP2 q11EdgeS003G001082P01AtanP3 q11EdgeS003G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66fd82d62a6db181 : q11EdgeS003G001082P01AtanP4 = N3.frac (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP4_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP4 = N3.frac (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66fd82d62a6db181
  have hBridge2 : q11EdgeS003G001082P01AtanP3 = N3.frac (38274191198039576408324125517149828875235166307433573377084969009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_372a26cadb82b9b8
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38274191198039576408324125517149828875235166307433573377084969009 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP3 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP3 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 3 q11EdgeS003G001082P01AtanP3 q11EdgeS003G001082P01AtanP4 q11EdgeS003G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4007955f91216393 : q11EdgeS003G001082P01AtanP5 = N3.frac (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP5_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP5 = N3.frac (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4007955f91216393
  have hBridge2 : q11EdgeS003G001082P01AtanP4 = N3.frac (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66fd82d62a6db181
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128985639953663794824050571995898073482633844044077754400560441381721552966918154093121 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP4 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP4 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 4 q11EdgeS003G001082P01AtanP4 q11EdgeS003G001082P01AtanP5 q11EdgeS003G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db13253520024e6b : q11EdgeS003G001082P01AtanP6 = N3.frac (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanP6_exact : (q11EdgeS003G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P01AtanP6 = N3.frac (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db13253520024e6b
  have hBridge2 : q11EdgeS003G001082P01AtanP5 = N3.frac (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4007955f91216393
  have hBridge3 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58052064663 : Int) * (58052064663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3370042211637133303569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P01AtanDown ^ 2) = (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanDown) := pow_two q11EdgeS003G001082P01AtanDown
  have hBridge10 : (q11EdgeS003G001082P01AtanDown ^ 2) = N3.frac (3370042211637133303569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434687051338876119556133155306267370519726447360726194902988484024324898669579493890321771616720581987648849 : Int) * (3370042211637133303569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P01AtanP5 * (q11EdgeS003G001082P01AtanDown ^ 2)) = N3.frac (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P01AtanP5 * (q11EdgeS003G001082P01AtanDown ^ 2)) = q11EdgeS003G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P01AtanDown ^ 2) 5 q11EdgeS003G001082P01AtanP5 q11EdgeS003G001082P01AtanP6 q11EdgeS003G001082P01AtanP5_exact hBridge19
def q11EdgeS003G001082P01AtanSeries : QI := ⟨((220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Rat) / (5005 * 2 ^ 507)), ((220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G001082P01AtanShifted : QI := ⟨((220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Rat) / (5005 * 2 ^ 507)), ((220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G001082P01AtanPositive : QI := ⟨((58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Rat) / (95462799072265625 * 2 ^ 507)), ((58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G001082P01AtanValue : QI := ⟨((1611433373527 : Rat) / 1099511627776), ((1611433373529 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12dbb19eaa332d7d : q11EdgeS003G001082P01AtanSeries.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4398b387934e7bb5 : q11EdgeS003G001082P01AtanSeries.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanSeries_exact : atser q11EdgeS003G001082P01AtanRatio = q11EdgeS003G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P01AtanRatio q11EdgeS003G001082P01AtanDown q11EdgeS003G001082P01AtanUp q11EdgeS003G001082P01AtanH0 q11EdgeS003G001082P01AtanP6 q11EdgeS003G001082P01AtanSeries
    q11EdgeS003G001082P01AtanDown_exact q11EdgeS003G001082P01AtanUp_exact q11EdgeS003G001082P01AtanH0_exact q11EdgeS003G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01AtanDown = N3.frac (58052064663) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P01AtanUp = N3.frac (116104129327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P01AtanH0 = N3.frac (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcca7abcb116755b
  have hBridge7 : q11EdgeS003G001082P01AtanP6 = N3.frac (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db13253520024e6b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58052064663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58052064663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (58052064663 : Int) * (967280828332375390691196813290841111000616669568488008039392785328155307235607011982912840108361119255780079606291236333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (56152649193631258636795245670019446001466559534665570149842893825125749570148090035688272045063559621991599617811706433213531000779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) = N3.frac (56152649193631258636795245670019446001466559534665570149842893825125749570148090035688272045063559621991599617811706433213531000779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58052064663 : Int) * (1464913711864090185242256963891182194678989007528341092325603702794290081591961938474731330627049836797428824255352166518490442081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) = N3.frac (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat)) = N3.frac (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((56152649193631258636795245670019446001466559534665570149842893825125749570148090035688272045063559621991599617811706433213531000779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) - ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat))) = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((56152649193631258636795245670019446001466559534665570149842893825125749570148090035688272045063559621991599617811706433213531000779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (85041265526849513701347149587872964861018924392501450896805999205126361603756120433369930797113529462687934937811766794568550728833668283703 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (220624259212348840816768262959107642333414453287579051829089787663437596550041685873097717651855205865496794680755796974396887181885530646426713894583586743 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) + ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat))) = N3.frac (220624259212348840816768262959107642333414453287579051829089787663437596550041685873097717651855205865496794680755796974396887181885530646426713894583586743) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116104129327 : Int) * 549755813888 - (58052064663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G001082P01AtanUp - q11EdgeS003G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((220624259212348840816768262959107642333414453287579051829089787663437596550041685873097717651855205865496794680755796974396887181885530646426713894583586743 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) + ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P01AtanUp - q11EdgeS003G001082P01AtanDown)) = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082P01AtanSeries.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12dbb19eaa332d7d
  have hBridge52 : q11EdgeS003G001082P01AtanSeries.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4398b387934e7bb5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) - ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat))) = q11EdgeS003G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanH0) + ((q11EdgeS003G001082P01AtanDown * q11EdgeS003G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P01AtanUp - q11EdgeS003G001082P01AtanDown)) = q11EdgeS003G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7d7ca73cd4b57b4 : q11EdgeS003G001082P01AtanShifted.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af413aa9297d8c56 : q11EdgeS003G001082P01AtanShifted.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanShifted_exact : atanS q11EdgeS003G001082P01AtanReduced = q11EdgeS003G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P01AtanReduced q11EdgeS003G001082P01AtanRatio q11EdgeS003G001082P01AtanIndex q11EdgeS003G001082P01AtanSeries q11EdgeS003G001082P01AtanShifted
    q11EdgeS003G001082P01AtanIndex_exact q11EdgeS003G001082P01AtanRatio_exact q11EdgeS003G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01AtanSeries.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12dbb19eaa332d7d
  have hBridge5 : q11EdgeS003G001082P01AtanSeries.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4398b387934e7bb5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082P01AtanSeries.lo) = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082P01AtanSeries.hi) = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082P01AtanShifted.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7d7ca73cd4b57b4
  have hBridge17 : q11EdgeS003G001082P01AtanShifted.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af413aa9297d8c56
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082P01AtanSeries.lo) = q11EdgeS003G001082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082P01AtanSeries.hi) = q11EdgeS003G001082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_86d65c8fc7391e2a : q11EdgeS003G001082P01AtanPositive.lo = N3.frac (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8abdd41f1ff73be : q11EdgeS003G001082P01AtanPositive.hi = N3.frac (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P01AtanPositive_exact : atanP q11EdgeS003G001082P01AtanMagnitude = q11EdgeS003G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P01AtanMagnitude q11EdgeS003G001082P01AtanReduced q11EdgeS003G001082P01AtanShifted q11EdgeS003G001082P01AtanPositive
    q11EdgeS003G001082P01AtanReduced_exact q11EdgeS003G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01AtanMagnitude = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt7 : (1 : Int) * 535058688925000000000 < (5067031236790141890143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4531972547865141890142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P01AtanShifted.lo = N3.frac (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7d7ca73cd4b57b4
  have hBridge24 : q11EdgeS003G001082P01AtanShifted.hi = N3.frac (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af413aa9297d8c56
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (220624259214256110286291156161996423355767333824721597447258510882437850527449521023585135489831540343747866130420705884341057121777097677466122814012051383 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P01AtanShifted.hi) = N3.frac (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (220624259212283359042312588833557605028231791104636067257307561546247055930653738574662825439121511018783017263069527264494772121453712862365511970005135433 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P01AtanShifted.lo) = N3.frac (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P01AtanPositive.lo = N3.frac (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86d65c8fc7391e2a
  have hBridge46 : q11EdgeS003G001082P01AtanPositive.hi = N3.frac (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8abdd41f1ff73be
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P01AtanShifted.hi) = q11EdgeS003G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P01AtanShifted.lo) = q11EdgeS003G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P01AtanValue_exact : atanI q11EdgeS003G001082P01AtanArgument = q11EdgeS003G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P01AtanArgument q11EdgeS003G001082P01AtanMagnitude q11EdgeS003G001082P01AtanPositive q11EdgeS003G001082P01AtanValue
    q11EdgeS003G001082P01AtanMagnitude_exact q11EdgeS003G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01AtanArgument = N3.frac (5067031236790141890143) (535058688925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt7 : (0 : Int) * 535058688925000000000 ≤ (5067031236790141890143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067031236790141890143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P01AtanPositive.lo = N3.frac (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86d65c8fc7391e2a
  have hBridge10 : q11EdgeS003G001082P01AtanPositive.hi = N3.frac (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8abdd41f1ff73be
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1611433373527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37710362762709143753618337405521692931603745469734346507722218479613194406233376926074937276526921144556763681040649650058503927259969418537697511061171749133473697234944 rfl
  have hInt13 : (58621171483995927339741981163469404039738481304190681493697769970785796488887728428579435123120142506089137484451856841799468743414271043192328819288717197962147812858469 : Int) * 1099511627776 < ((1611433373527 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2287977062779601508627791580372188310691892812603395854005987812674768608916516011402520760804988783519866822031709127776291895523615523434737255991628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P01AtanPositive.lo) = N3.frac (1611433373527) 1099511627776 := root129_rdn_cert (1611433373527 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1611433373529 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39083615325235001440377146142206242950611392812131288703096343763643372458938006913857592089871668944780434932679809128697494066700238323480104262356743023354471207927807 rfl
  have hInt17 : (58621171484033554583822789652766350373920491801416704133817919528625684865704833938513056450088401990555059642256145988528594819672373178556047530382137151137280982787483 : Int) * 1099511627776 ≤ (1611433373529 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 914724500253743821868982843687638291684245470206453658631862528644590556211886023619865947460240983296195570392549649137301756083346618492330504696056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G001082P01AtanPositive.hi) = N3.frac (1611433373529) 1099511627776 := root129_rup_cert (1611433373529 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P01AtanValue.lo = N3.frac (1611433373527) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G001082P01AtanValue.hi = N3.frac (1611433373529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611433373527 : Int) * 1099511627776 = (1611433373527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P01AtanPositive.lo) = q11EdgeS003G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611433373529 : Int) * 1099511627776 = (1611433373529 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P01AtanPositive.hi) = q11EdgeS003G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P01 : EV := ⟨⟨((-19596700287 : Rat) / 68719476736), ((-313547204589 : Rat) / 1099511627776)⟩, ⟨((193324908983 : Rat) / 274877906944), ((773299635933 : Rat) / 1099511627776)⟩, ⟨((1611433373527 : Rat) / 1099511627776), ((1611433373529 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G001082P01AtU_exact : edge q11EdgeS003G001082P01U q11EdgeS003G001082Y = q11EdgeS003G001082P01 := by
  refine q11Edge082_exact q11EdgeS003G001082P01U q11EdgeS003G001082Y q11EdgeS003G001082P01LogArgument q11EdgeS003G001082P01AtanArgument q11EdgeS003G001082P01LogValue q11EdgeS003G001082P01AtanValue q11EdgeS003G001082P01
    q11EdgeS003G001082P01LogArgument_exact q11EdgeS003G001082P01AtanArgument_exact q11EdgeS003G001082P01LogValue_exact q11EdgeS003G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P01U = N3.frac (5067031236790141890143) (2521836944420902722500) := rfl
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
  have hInt17 : 0 < (2521836944420902722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521836944420902722499 rfl
  have hInt18 : (0 : Int) * 2521836944420902722500 ≤ (5067031236790141890143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067031236790141890143 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P01LogValue.lo = N3.frac (193324908983) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G001082P01LogValue.hi = N3.frac (773299635933) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (193324908983 : Int) * (274877906944 : Int) = (193324908983 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) = N3.frac (193324908983) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (773299635933 : Int) * (1099511627776 : Int) = (773299635933 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) = N3.frac (773299635933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P01AtanValue.lo = N3.frac (1611433373527) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G001082P01AtanValue.hi = N3.frac (1611433373529) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((193324908983 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81552997961 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-81552997961) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693197260936470198523831255040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5067031236790141890143 : Int) * (-81552997961 : Int) * (693197260936470198523831255040000 : Int) = (-413231588122269749751732764998423 : Int) * 2521836944420902722500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-413231588122269749751732764998423) (693197260936470198523831255040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (1611433373527 : Int) * (8664965761705877481547890688 : Int) = (2694410712904207572151484375 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.lo) = N3.frac (2694410712904207572151484375) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693197260936470198523831255040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693197260936470198523831255040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-413231588122269749751732764998423 : Int) * 8664965761705877481547890688 + (2694410712904207572151484375 : Int) * 693197260936470198523831255040000) * (693197260936470198523831255040000 : Int) = (-197678731089933143979614014998423 : Int) * 693197260936470198523831255040000 * 8664965761705877481547890688 := rfl
  have hBridge57 : ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.lo)) = N3.frac (-197678731089933143979614014998423) (693197260936470198523831255040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((773299635933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-326211991843 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-326211991843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5067031236790141890143 : Int) * (-326211991843 : Int) * (2772789043745880794095325020160000 : Int) = (-1652926352484011967770140918103549 : Int) * 2521836944420902722500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1652926352484011967770140918103549) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (1611433373529 : Int) * (8664965761705877481547890688 : Int) = (2694410712907551688957265625 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.hi) = N3.frac (2694410712907551688957265625) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1652926352484011967770140918103549 : Int) * 8664965761705877481547890688 + (2694410712907551688957265625 : Int) * 2772789043745880794095325020160000) * (2772789043745880794095325020160000 : Int) = (-790714924353595427303815918103549 : Int) * 2772789043745880794095325020160000 * 8664965761705877481547890688 := rfl
  have hBridge77 : ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.hi)) = N3.frac (-790714924353595427303815918103549) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693197260936470198523831255040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-313547204592 : Int) * 693197260936470198523831255040000 ≤ (-197678731089933143979614014998423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74861066823794720612060340682752 rfl
  have hInt80 : (-197678731089933143979614014998423 : Int) * 1099511627776 < ((-313547204592 : Int)+1) * 693197260936470198523831255040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618336194112675477911770914357247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.lo))) = N3.frac (-313547204592) 1099511627776 := root129_rdn_cert (-313547204592 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772789043745880794095325020160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-313547204589 : Int)-1) * 2772789043745880794095325020160000 < (-790714924353595427303815918103549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501732442989623048360326621822975 rfl
  have hInt84 : (-790714924353595427303815918103549 : Int) * 1099511627776 ≤ (-313547204589 : Int) * 2772789043745880794095325020160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1271056600756257745734998398337024 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.hi))) = N3.frac (-313547204589) 1099511627776 := root129_rup_cert (-313547204589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P01.g.lo = N3.frac (-19596700287) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-313547204592 : Int) * 68719476736 = (-19596700287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.lo))) = q11EdgeS003G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P01.g.hi = N3.frac (-313547204589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-313547204589 : Int) * 1099511627776 = (-313547204589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P01AtanValue.hi))) = q11EdgeS003G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P01.l.lo = N3.frac (193324908983) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (193324908983 : Int) * 274877906944 = (193324908983 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.lo) = q11EdgeS003G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P01.l.hi = N3.frac (773299635933) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (773299635933 : Int) * 1099511627776 = (773299635933 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P01LogValue.hi) = q11EdgeS003G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P01.a.lo = N3.frac (1611433373527) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1611433373527 : Int) * 1099511627776 = (1611433373527 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G001082P01AtanValue.lo = q11EdgeS003G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P01.a.hi = N3.frac (1611433373529) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1611433373529 : Int) * 1099511627776 = (1611433373529 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G001082P01AtanValue.hi = q11EdgeS003G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P01_exact : edge (q11EdgeS003G001082X - pinnedEdge 1) q11EdgeS003G001082Y = q11EdgeS003G001082P01 := by
  rw [q11EdgeS003G001082P01U_exact]
  exact q11EdgeS003G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
