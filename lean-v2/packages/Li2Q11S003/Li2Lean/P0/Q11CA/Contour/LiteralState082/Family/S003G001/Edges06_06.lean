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
def q11EdgeS003G001082P06U : Rat := ((6981766293054155377161 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082P06LogArgument : Rat := ((49890211773203721893320176473221450160419921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082P06AtanArgument : Rat := ((6981766293054155377161 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082P06U_exact : q11EdgeS003G001082X - pinnedEdge 6 = q11EdgeS003G001082P06U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (32 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (6981766293054155377161 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 6) = N3.frac (6981766293054155377161) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P06U = N3.frac (6981766293054155377161) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6981766293054155377161 : Int) * 5043673888841805445000 = (6981766293054155377161 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 6) = q11EdgeS003G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P06LogArgument_exact : q11EdgeS003G001082P06U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P06LogArgument := by
  have hBridge1 : q11EdgeS003G001082P06U = N3.frac (6981766293054155377161) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6981766293054155377161 : Int) * (6981766293054155377161 : Int) * (25438646296984620828154076727231648025000000 : Int) = (48745060570827162222697676473221450160419921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082P06U * q11EdgeS003G001082P06U) = N3.frac (48745060570827162222697676473221450160419921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06U ^ 2) = (q11EdgeS003G001082P06U * q11EdgeS003G001082P06U) := pow_two q11EdgeS003G001082P06U
  have hBridge8 : (q11EdgeS003G001082P06U ^ 2) = N3.frac (48745060570827162222697676473221450160419921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((48745060570827162222697676473221450160419921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P06U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P06LogArgument = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 = (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P06U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P06AtanArgument_exact : q11EdgeS003G001082P06U / q11EdgeS003G001082Y = q11EdgeS003G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P06U = N3.frac (6981766293054155377161) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6981766293054155377161 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (6981766293054155377161 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P06U / q11EdgeS003G001082Y) = N3.frac (6981766293054155377161) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P06AtanArgument = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6981766293054155377161 : Int) * 1070117377850000000000 = (6981766293054155377161 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P06U / q11EdgeS003G001082Y) = q11EdgeS003G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P06LogK : Int := 1
def q11EdgeS003G001082P06LogDown : Rat := ((1078179776479 : Rat) / 1099511627776)
def q11EdgeS003G001082P06LogUp : Rat := ((33693118015 : Rat) / 34359738368)
def q11EdgeS003G001082P06LogY : Rat := ((-21331851297 : Rat) / 2177691404255)
theorem q11EdgeS003G001082P06LogK_exact : logRed q11EdgeS003G001082P06LogArgument = q11EdgeS003G001082P06LogK := by
  have hBridge1 : q11EdgeS003G001082P06LogArgument = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10884977226822419161501693517532320180658481 : Int) * 49890211773203721893320176473221450160419921 + (-21347591088486549598285575015265294622929170 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P06LogArgument.num = (49890211773203721893320176473221450160419921 : Int) ∧ q11EdgeS003G001082P06LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (10884977226822419161501693517532320180658481) (-21347591088486549598285575015265294622929170) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49890211773203721893320176473221450160419921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49890211773203721893320176473221450160419921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49890211773203721893320176473221450160419921 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49890211773203721893320176473221450160419921 : Int) * 1 * (50877292593969241656308153454463296050000000 : Int) = (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P06LogArgument / pow2z (1 : Int)) = N3.frac (49890211773203721893320176473221450160419921) (50877292593969241656308153454463296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50877292593969241656308153454463296050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50877292593969241656308153454463296049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49890211773203721893320176473221450160419921 : Int) * 3 ≤ (4 : Int) * 50877292593969241656308153454463296050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53838535056265800945272084398188833718740237 rfl
  have hBridge42 : (q11EdgeS003G001082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50877292593969241656308153454463296050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50877292593969241656308153454463296049999999 rfl
  have hInt45 : (2 : Int) * 50877292593969241656308153454463296050000000 ≤ (49890211773203721893320176473221450160419921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47916050131672682367344222510737758381259763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49890211773203721893320176473221450160419921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G001082P06LogDown_exact : rdn (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK) = q11EdgeS003G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogArgument = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50877292593969241656308153454463296050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49890211773203721893320176473221450160419921 : Int) * 1 * (50877292593969241656308153454463296050000000 : Int) = (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK) = N3.frac (49890211773203721893320176473221450160419921) (50877292593969241656308153454463296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50877292593969241656308153454463296050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078179776479 : Int) * 50877292593969241656308153454463296050000000 ≤ (49890211773203721893320176473221450160419921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22144524986615223336827300303960058457325696 rfl
  have hInt18 : (49890211773203721893320176473221450160419921 : Int) * 1099511627776 < ((1078179776479 : Int)+1) * 50877292593969241656308153454463296050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28732767607354018319480853150503237592674303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK)) = N3.frac (1078179776479) 1099511627776 := root129_rdn_cert (1078179776479 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P06LogDown = N3.frac (1078179776479) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078179776479 : Int) * 1099511627776 = (1078179776479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK)) = q11EdgeS003G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P06LogUp_exact : rup (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK) = q11EdgeS003G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogArgument = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50877292593969241656308153454463296050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49890211773203721893320176473221450160419921 : Int) * 1 * (50877292593969241656308153454463296050000000 : Int) = (49890211773203721893320176473221450160419921 : Int) * 25438646296984620828154076727231648025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK) = N3.frac (49890211773203721893320176473221450160419921) (50877292593969241656308153454463296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50877292593969241656308153454463296050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078179776480 : Int)-1) * 50877292593969241656308153454463296050000000 < (49890211773203721893320176473221450160419921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22144524986615223336827300303960058457325695 rfl
  have hInt18 : (49890211773203721893320176473221450160419921 : Int) * 1099511627776 ≤ (1078179776480 : Int) * 50877292593969241656308153454463296050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28732767607354018319480853150503237592674304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK)) = N3.frac (1078179776480) 1099511627776 := root129_rup_cert (1078179776480 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P06LogUp = N3.frac (33693118015) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078179776480 : Int) * 34359738368 = (33693118015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P06LogArgument / pow2z q11EdgeS003G001082P06LogK)) = q11EdgeS003G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P06LogY_exact : logCoordinate q11EdgeS003G001082P06LogDown = q11EdgeS003G001082P06LogY := by
  have hBridge1 : q11EdgeS003G001082P06LogDown = N3.frac (1078179776479) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1078179776479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21331851297 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P06LogDown - (1 : Rat)) = N3.frac (-21331851297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1078179776479 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2177691404255 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P06LogDown + (1 : Rat)) = N3.frac (2177691404255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21331851297 : Int) * 1099511627776 * (2177691404255 : Int) = (-21331851297 : Int) * 1099511627776 * (2177691404255 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P06LogDown - (1 : Rat)) / (q11EdgeS003G001082P06LogDown + (1 : Rat))) = N3.frac (-21331851297) (2177691404255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P06LogDown = ((q11EdgeS003G001082P06LogDown - (1 : Rat)) / (q11EdgeS003G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P06LogDown = N3.frac (-21331851297) (2177691404255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt23 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21331851297 : Int) * 2177691404255 = (-21331851297 : Int) * 2177691404255 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P06LogDown = q11EdgeS003G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P06LogH0 : Rat := ((184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668 : Rat) / 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125)
def q11EdgeS003G001082P06LogH1 : Rat := ((38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381 : Rat) / 116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375)
def q11EdgeS003G001082P06LogH2 : Rat := ((1642587484217524623058820261593704506147178743299317768185009639260720892128 : Rat) / 8212374512926171118569926222009455109468481182609079941012127043304535578125)
def q11EdgeS003G001082P06LogH3 : Rat := ((247406124275185545380514709429975528559510652496567 : Rat) / 1731713620055104716487979677472949665450542529298125)
def q11EdgeS003G001082P06LogH4 : Rat := ((52169833804745068038395156 : Rat) / 469491645364445269378397475)
def q11EdgeS003G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P06LogP1 : Rat := ((455047879757320582209 : Rat) / 4742339852166113832105025)
def q11EdgeS003G001082P06LogP2 : Rat := ((207068572871632890888035633659378727319681 : Rat) / 22489787273442918395947788019129216434422630250625)
def q11EdgeS003G001082P06LogP3 : Rat := ((94226115049610778429570805520962215439799128973569268984155329 : Rat) / 106654214453586637903505535350772144278811443929988051181975675887071890625)
def q11EdgeS003G001082P06LogP4 : Rat := ((42877393871094740808578597571759607314145862376229308255094926427868230754369941761 : Rat) / 505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625)
def q11EdgeS003G001082P06LogP5 : Rat := ((19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049 : Rat) / 2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625)
def q11EdgeS003G001082P06LogP6 : Rat := ((8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241 : Rat) / 11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625)
theorem q11EdgeS003G001082P06LogH6_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 6 0 = q11EdgeS003G001082P06LogH6 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P06LogH5_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 5 1 = q11EdgeS003G001082P06LogH5 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4742339852166113832105025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH6)) = q11EdgeS003G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 5 0 q11EdgeS003G001082P06LogH6 q11EdgeS003G001082P06LogH5 q11EdgeS003G001082P06LogH6_exact hBridge32
theorem q11EdgeS003G001082P06LogH4_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 4 2 = q11EdgeS003G001082P06LogH4 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH4 = N3.frac (52169833804745068038395156) (469491645364445269378397475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52165738373827252153155275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (1 : Int) * (52165738373827252153155275 : Int) = (455047879757320582209 : Int) * 4742339852166113832105025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH5) = N3.frac (455047879757320582209) (52165738373827252153155275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52165738373827252153155275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469491645364445269378397475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52165738373827252153155275 + (455047879757320582209 : Int) * 9) * (469491645364445269378397475 : Int) = (52169833804745068038395156 : Int) * 9 * 52165738373827252153155275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH5)) = N3.frac (52169833804745068038395156) (469491645364445269378397475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469491645364445269378397475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469491645364445269378397475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52169833804745068038395156 : Int) * 469491645364445269378397475 = (52169833804745068038395156 : Int) * 469491645364445269378397475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH5)) = q11EdgeS003G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 4 1 q11EdgeS003G001082P06LogH5 q11EdgeS003G001082P06LogH4 q11EdgeS003G001082P06LogH5_exact hBridge32
theorem q11EdgeS003G001082P06LogH3_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 3 3 = q11EdgeS003G001082P06LogH3 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH3 = N3.frac (247406124275185545380514709429975528559510652496567) (1731713620055104716487979677472949665450542529298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH4 = N3.frac (52169833804745068038395156) (469491645364445269378397475) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469491645364445269378397475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247387660007872102355425668210421380778648932756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (52169833804745068038395156 : Int) * (247387660007872102355425668210421380778648932756875 : Int) = (2637752473349003584148745650592540123102819956 : Int) * 4742339852166113832105025 * 469491645364445269378397475 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH4) = N3.frac (2637752473349003584148745650592540123102819956) (247387660007872102355425668210421380778648932756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247387660007872102355425668210421380778648932756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1731713620055104716487979677472949665450542529298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247387660007872102355425668210421380778648932756875 + (2637752473349003584148745650592540123102819956 : Int) * 7) * (1731713620055104716487979677472949665450542529298125 : Int) = (247406124275185545380514709429975528559510652496567 : Int) * 7 * 247387660007872102355425668210421380778648932756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH4)) = N3.frac (247406124275185545380514709429975528559510652496567) (1731713620055104716487979677472949665450542529298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1731713620055104716487979677472949665450542529298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1731713620055104716487979677472949665450542529298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247406124275185545380514709429975528559510652496567 : Int) * 1731713620055104716487979677472949665450542529298125 = (247406124275185545380514709429975528559510652496567 : Int) * 1731713620055104716487979677472949665450542529298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH4)) = q11EdgeS003G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 3 2 q11EdgeS003G001082P06LogH4 q11EdgeS003G001082P06LogH3 q11EdgeS003G001082P06LogH4_exact hBridge32
theorem q11EdgeS003G001082P06LogH2_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 2 4 = q11EdgeS003G001082P06LogH2 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH2 = N3.frac (1642587484217524623058820261593704506147178743299317768185009639260720892128) (8212374512926171118569926222009455109468481182609079941012127043304535578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH3 = N3.frac (247406124275185545380514709429975528559510652496567) (1731713620055104716487979677472949665450542529298125) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1731713620055104716487979677472949665450542529298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (247406124275185545380514709429975528559510652496567 : Int) * (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) = (112581632290399344835017191813484253482506777501779982584230599813776503 : Int) * 4742339852166113832105025 * 1731713620055104716487979677472949665450542529298125 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH3) = N3.frac (112581632290399344835017191813484253482506777501779982584230599813776503) (8212374512926171118569926222009455109468481182609079941012127043304535578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8212374512926171118569926222009455109468481182609079941012127043304535578125 + (112581632290399344835017191813484253482506777501779982584230599813776503 : Int) * 5) * (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) = (1642587484217524623058820261593704506147178743299317768185009639260720892128 : Int) * 5 * 8212374512926171118569926222009455109468481182609079941012127043304535578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH3)) = N3.frac (1642587484217524623058820261593704506147178743299317768185009639260720892128) (8212374512926171118569926222009455109468481182609079941012127043304535578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1642587484217524623058820261593704506147178743299317768185009639260720892128 : Int) * 8212374512926171118569926222009455109468481182609079941012127043304535578125 = (1642587484217524623058820261593704506147178743299317768185009639260720892128 : Int) * 8212374512926171118569926222009455109468481182609079941012127043304535578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH3)) = q11EdgeS003G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 2 3 q11EdgeS003G001082P06LogH3 q11EdgeS003G001082P06LogH2 q11EdgeS003G001082P06LogH3_exact hBridge32
theorem q11EdgeS003G001082P06LogH1_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 1 5 = q11EdgeS003G001082P06LogH1 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH1 = N3.frac (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381) (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH2 = N3.frac (1642587484217524623058820261593704506147178743299317768185009639260720892128) (8212374512926171118569926222009455109468481182609079941012127043304535578125) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8212374512926171118569926222009455109468481182609079941012127043304535578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (1642587484217524623058820261593704506147178743299317768185009639260720892128 : Int) * (38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125 : Int) = (747455952009095864230022998616139422237846127776728237877830605694516167205040406883426844950752 : Int) * 4742339852166113832105025 * 8212374512926171118569926222009455109468481182609079941012127043304535578125 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH2) = N3.frac (747455952009095864230022998616139422237846127776728237877830605694516167205040406883426844950752) (38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125 + (747455952009095864230022998616139422237846127776728237877830605694516167205040406883426844950752 : Int) * 3) * (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 : Int) = (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381 : Int) * 3 * 38945870933563059430389382822148686412860480680131461056650632555949405846932991928085737974092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH2)) = N3.frac (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381) (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381 : Int) * 116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 = (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381 : Int) * 116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH2)) = q11EdgeS003G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 1 4 q11EdgeS003G001082P06LogH2 q11EdgeS003G001082P06LogH1 q11EdgeS003G001082P06LogH2_exact hBridge32
theorem q11EdgeS003G001082P06LogH0_exact : hsum (q11EdgeS003G001082P06LogY ^ 2) 0 6 = q11EdgeS003G001082P06LogH0 := by
  have hBridge1 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt2 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge6 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge8 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P06LogH0 = N3.frac (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668) (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P06LogH1 = N3.frac (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381) (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375) := rfl
  have hInt19 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455047879757320582209 : Int) * (38948113301419086717982072891144534831127194218514791241364266047766489395434607049306388254627430381 : Int) * (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) = (5907752126119550314169204429435320296297435969011314835269608933871977831136999791338627144528857884237218937840178230543 : Int) * 4742339852166113832105025 * 116837612800689178291168148466446059238581442040394383169951897667848217540798975784257213922277734375 := rfl
  have hBridge23 : ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH1) = N3.frac (5907752126119550314169204429435320296297435969011314835269608933871977831136999791338627144528857884237218937840178230543) (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 + (5907752126119550314169204429435320296297435969011314835269608933871977831136999791338627144528857884237218937840178230543 : Int) * 1) * (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) = (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668 : Int) * 1 * 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH1)) = N3.frac (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668) (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668 : Int) * 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 = (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668 : Int) * 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P06LogY ^ 2) * q11EdgeS003G001082P06LogH1)) = q11EdgeS003G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 0 5 q11EdgeS003G001082P06LogH1 q11EdgeS003G001082P06LogH0 q11EdgeS003G001082P06LogH1_exact hBridge32
theorem q11EdgeS003G001082P06LogP0_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P06LogP0 := by
  have hBridge1 : q11EdgeS003G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P06LogP1_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P06LogP1 := by
  have hBridge1 : q11EdgeS003G001082P06LogP1 = N3.frac (455047879757320582209) (4742339852166113832105025) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (455047879757320582209 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 1 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP0 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455047879757320582209 : Int) * 4742339852166113832105025 = (455047879757320582209 : Int) * 4742339852166113832105025 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP0 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 0 q11EdgeS003G001082P06LogP0 q11EdgeS003G001082P06LogP1 q11EdgeS003G001082P06LogP0_exact hBridge19
theorem q11EdgeS003G001082P06LogP2_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P06LogP2 := by
  have hBridge1 : q11EdgeS003G001082P06LogP2 = N3.frac (207068572871632890888035633659378727319681) (22489787273442918395947788019129216434422630250625) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP1 = N3.frac (455047879757320582209) (4742339852166113832105025) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22489787273442918395947788019129216434422630250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455047879757320582209 : Int) * (455047879757320582209 : Int) * (22489787273442918395947788019129216434422630250625 : Int) = (207068572871632890888035633659378727319681 : Int) * 4742339852166113832105025 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP1 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (207068572871632890888035633659378727319681) (22489787273442918395947788019129216434422630250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22489787273442918395947788019129216434422630250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22489787273442918395947788019129216434422630250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207068572871632890888035633659378727319681 : Int) * 22489787273442918395947788019129216434422630250625 = (207068572871632890888035633659378727319681 : Int) * 22489787273442918395947788019129216434422630250625 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP1 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 1 q11EdgeS003G001082P06LogP1 q11EdgeS003G001082P06LogP2 q11EdgeS003G001082P06LogP1_exact hBridge19
theorem q11EdgeS003G001082P06LogP3_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P06LogP3 := by
  have hBridge1 : q11EdgeS003G001082P06LogP3 = N3.frac (94226115049610778429570805520962215439799128973569268984155329) (106654214453586637903505535350772144278811443929988051181975675887071890625) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP2 = N3.frac (207068572871632890888035633659378727319681) (22489787273442918395947788019129216434422630250625) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (22489787273442918395947788019129216434422630250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106654214453586637903505535350772144278811443929988051181975675887071890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207068572871632890888035633659378727319681 : Int) * (455047879757320582209 : Int) * (106654214453586637903505535350772144278811443929988051181975675887071890625 : Int) = (94226115049610778429570805520962215439799128973569268984155329 : Int) * 22489787273442918395947788019129216434422630250625 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP2 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (94226115049610778429570805520962215439799128973569268984155329) (106654214453586637903505535350772144278811443929988051181975675887071890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106654214453586637903505535350772144278811443929988051181975675887071890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106654214453586637903505535350772144278811443929988051181975675887071890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94226115049610778429570805520962215439799128973569268984155329 : Int) * 106654214453586637903505535350772144278811443929988051181975675887071890625 = (94226115049610778429570805520962215439799128973569268984155329 : Int) * 106654214453586637903505535350772144278811443929988051181975675887071890625 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP2 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 2 q11EdgeS003G001082P06LogP2 q11EdgeS003G001082P06LogP3 q11EdgeS003G001082P06LogP2_exact hBridge19
theorem q11EdgeS003G001082P06LogP4_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P06LogP4 := by
  have hBridge1 : q11EdgeS003G001082P06LogP4 = N3.frac (42877393871094740808578597571759607314145862376229308255094926427868230754369941761) (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP3 = N3.frac (94226115049610778429570805520962215439799128973569268984155329) (106654214453586637903505535350772144278811443929988051181975675887071890625) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (106654214453586637903505535350772144278811443929988051181975675887071890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94226115049610778429570805520962215439799128973569268984155329 : Int) * (455047879757320582209 : Int) * (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 : Int) = (42877393871094740808578597571759607314145862376229308255094926427868230754369941761 : Int) * 106654214453586637903505535350772144278811443929988051181975675887071890625 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP3 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (42877393871094740808578597571759607314145862376229308255094926427868230754369941761) (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42877393871094740808578597571759607314145862376229308255094926427868230754369941761 : Int) * 505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 = (42877393871094740808578597571759607314145862376229308255094926427868230754369941761 : Int) * 505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP3 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 3 q11EdgeS003G001082P06LogP3 q11EdgeS003G001082P06LogP4 q11EdgeS003G001082P06LogP3_exact hBridge19
theorem q11EdgeS003G001082P06LogP5_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P06LogP5 := by
  have hBridge1 : q11EdgeS003G001082P06LogP5 = N3.frac (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049) (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP4 = N3.frac (42877393871094740808578597571759607314145862376229308255094926427868230754369941761) (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42877393871094740808578597571759607314145862376229308255094926427868230754369941761 : Int) * (455047879757320582209 : Int) * (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 : Int) = (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049 : Int) * 505790531604715057537524452235697226141045203638070922813644578648693582427701193871243350312890625 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP4 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049) (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049 : Int) * 2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 = (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049 : Int) * 2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP4 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 4 q11EdgeS003G001082P06LogP4 q11EdgeS003G001082P06LogP5 q11EdgeS003G001082P06LogP4_exact hBridge19
theorem q11EdgeS003G001082P06LogP6_exact : (q11EdgeS003G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P06LogP6 := by
  have hBridge1 : q11EdgeS003G001082P06LogP6 = N3.frac (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241) (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625) := rfl
  have hBridge2 : q11EdgeS003G001082P06LogP5 = N3.frac (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049) (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625) := rfl
  have hBridge3 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hInt4 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge8 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge10 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge9.trans hBridge8
  have hInt11 : (2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19511267170561194103060513235174454540956660838667205995432505144500304469173801137330778484409942730049 : Int) * (455047879757320582209 : Int) * (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 : Int) = (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241 : Int) * 2398630594877324531911972173319261322006985981168392814098566229277887005197397175087027848738214345666007493582236337890625 * 4742339852166113832105025 := rfl
  have hBridge15 : (q11EdgeS003G001082P06LogP5 * (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241) (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241 : Int) * 11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 = (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241 : Int) * 11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 := rfl
  have hBridge19 : (q11EdgeS003G001082P06LogP5 * (q11EdgeS003G001082P06LogY ^ 2)) = q11EdgeS003G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06LogY ^ 2) 5 q11EdgeS003G001082P06LogP5 q11EdgeS003G001082P06LogP6 q11EdgeS003G001082P06LogP5_exact hBridge19
def q11EdgeS003G001082P06LogPositive : QI := ⟨((370290942813 : Rat) / 549755813888), ((185145471407 : Rat) / 274877906944)⟩
theorem q11EdgeS003G001082P06LogPositive_exact : logPos q11EdgeS003G001082P06LogArgument q11EdgeS003G001082P06LogK = q11EdgeS003G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P06LogArgument q11EdgeS003G001082P06LogK q11EdgeS003G001082P06LogDown q11EdgeS003G001082P06LogUp q11EdgeS003G001082P06LogY q11EdgeS003G001082P06LogH0 q11EdgeS003G001082P06LogP6 q11EdgeS003G001082P06LogPositive
    q11EdgeS003G001082P06LogDown_exact q11EdgeS003G001082P06LogUp_exact q11EdgeS003G001082P06LogY_exact q11EdgeS003G001082P06LogH0_exact q11EdgeS003G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06LogDown = N3.frac (1078179776479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P06LogUp = N3.frac (33693118015) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G001082P06LogY = N3.frac (-21331851297) (2177691404255) := rfl
  have hBridge7 : q11EdgeS003G001082P06LogH0 = N3.frac (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668) (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125) := rfl
  have hBridge8 : q11EdgeS003G001082P06LogP6 = N3.frac (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241) (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1078179776479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078179776478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2177691404255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177691404254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21331851297 : Int) * 1 < (0 : Int) * 2177691404255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21331851296 rfl
  have hBridge16 : q11EdgeS003G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082P06LogY) = N3.frac (21331851297) (2177691404255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21331851297) (2177691404255))
  have hInt18 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21331851297 : Int) * (184700463557680108507536026550012557114834217985935258000424869263331171378030719481492482979987033474166814224770038195808668 : Int) * (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) = (-3940002823099399656977583122235111801856362890883253761134392873946046482700973880677118590552386825059087772015018788814000674439642396 : Int) * 2177691404255 * 184694555805553988957221857345583121794537920549966246685589599654397299400199582481701144352842504616282577005832198017578125 := rfl
  have hBridge22 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0) = N3.frac (-3940002823099399656977583122235111801856362890883253761134392873946046482700973880677118590552386825059087772015018788814000674439642396) (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3940002823099399656977583122235111801856362890883253761134392873946046482700973880677118590552386825059087772015018788814000674439642396 : Int) * (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) = (-7880005646198799313955166244470223603712725781766507522268785747892092965401947761354237181104773650118175544030037577628001348879284792 : Int) * 1 * 402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) = N3.frac (-7880005646198799313955166244470223603712725781766507522268785747892092965401947761354237181104773650118175544030037577628001348879284792) (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24771504227348337501939774943686704881796474327415179498765018129892287523440812455543430882700812823813431117874402065225609764507727181687651218269105224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21331851297 : Int) * (8878560757342486829549745579709609165864915196199175497253643817717732254348117344882626241282510531848815474220055599098241 : Int) * (24771504227348337501939774943686704881796474327415179498765018129892287523440812455543430882700812823813431117874402065225609764507727181687651218269105224609375 : Int) = (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 2177691404255 * 11375121460711648898742819519577479079907419776011012557536003355469279644452390071613687379205599574528147068155357683014481676917632887011962890625 := rfl
  have hBridge32 : ((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) = N3.frac (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577) (24771504227348337501939774943686704881796474327415179498765018129892287523440812455543430882700812823813431117874402065225609764507727181687651218269105224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2177691404255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21331851297 : Int) * (-21331851297 : Int) * (4742339852166113832105025 : Int) = (455047879757320582209 : Int) * 2177691404255 * 2177691404255 := rfl
  have hBridge37 : (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) = N3.frac (455047879757320582209) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082P06LogY ^ 2) = (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogY) := pow_two q11EdgeS003G001082P06LogY
  have hBridge39 : (q11EdgeS003G001082P06LogY ^ 2) = N3.frac (455047879757320582209) (4742339852166113832105025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4742339852166113832105025 - (455047879757320582209 : Int) * 1) * (4742339852166113832105025 : Int) = (4741884804286356511522816 : Int) * 1 * 4742339852166113832105025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2)) = N3.frac (4741884804286356511522816) (4742339852166113832105025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24771504227348337501939774943686704881796474327415179498765018129892287523440812455543430882700812823813431117874402065225609764507727181687651218269105224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4742339852166113832105025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24769127295110571864165020883712573877096599981574464359066485167518714206292223614077613704620281976794056893541504659080837817963086252266140939059200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4741884804286356511522816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 4742339852166113832105025 * (24769127295110571864165020883712573877096599981574464359066485167518714206292223614077613704620281976794056893541504659080837817963086252266140939059200000000000 : Int) = (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 24771504227348337501939774943686704881796474327415179498765018129892287523440812455543430882700812823813431117874402065225609764507727181687651218269105224609375 * (4741884804286356511522816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))) = N3.frac (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577) (24769127295110571864165020883712573877096599981574464359066485167518714206292223614077613704620281976794056893541504659080837817963086252266140939059200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24769127295110571864165020883712573877096599981574464359066485167518714206292223614077613704620281976794056893541504659080837817963086252266140939059200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * (12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 : Int) = (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 1 * 24769127295110571864165020883712573877096599981574464359066485167518714206292223614077613704620281976794056893541504659080837817963086252266140939059200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2)))) = N3.frac (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577) (12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((33693118015 : Int) * 1099511627776 - (1078179776479 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078179776479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1078179776479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1078179776479 : Int) = (1 : Int) * 1099511627776 * (1078179776479 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) / q11EdgeS003G001082P06LogDown) = N3.frac (1) (1078179776479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7880005646198799313955166244470223603712725781766507522268785747892092965401947761354237181104773650118175544030037577628001348879284792 : Int) * 12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 - (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875) * (190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000 : Int) = (-3736607903140077775751523873480879109472675484876394778522337160017469399693443709599489258697567576985441882357713920779515623053662120876014430996049603517513 : Int) * 402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 * 12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) = N3.frac (-3736607903140077775751523873480879109472675484876394778522337160017469399693443709599489258697567576985441882357713920779515623053662120876014430996049603517513) (190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3736607903140077775751523873480879109472675484876394778522337160017469399693443709599489258697567576985441882357713920779515623053662120876014430996049603517513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000) * (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Int) = (6272558733803186406835359708178919590566767159670563527083723922592178447916868681159131969547120487426392801687047607198973217248751715875431098717312931825183304374011 : Int) * 190722280172351403354070660804586818853643819858123375564811935789894099388450121828397625525576171221314238080269585874922451198315764142449285230755840000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogK : Rat) * L2.lo)) = N3.frac (6272558733803186406835359708178919590566767159670563527083723922592178447916868681159131969547120487426392801687047607198973217248751715875431098717312931825183304374011) (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7880005646198799313955166244470223603712725781766507522268785747892092965401947761354237181104773650118175544030037577628001348879284792 : Int) * 12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 + (189396137807009629948136158170548443168218579354836391301420761810958038369814620872942646897868557232235314181654763095035924306268577 : Int) * 402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875) * (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) = (-18683039515700388878757590200399173267880365411413615628151437894426126353662958129200127405949928933475594978620947332139764351029926629546555519447904852226707 : Int) * 402207746590450328940469229646482195322573979791303617637593354744007717616500298001840462886982057078683725057720892625792934205419921875 * 12384563647555285932082510441856286938548299990787232179533242583759357103146111807038806852310140988397028446770752329540418908981543126133070469529600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) = N3.frac (-18683039515700388878757590200399173267880365411413615628151437894426126353662958129200127405949928933475594978620947332139764351029926629546555519447904852226707) (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078179776479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18683039515700388878757590200399173267880365411413615628151437894426126353662958129200127405949928933475594978620947332139764351029926629546555519447904852226707 : Int) * 1078179776479 + (1 : Int) * 953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000) * (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) = (-18683039514815924690442024290018753339700676620190965048314400355630630807411469054443277818805143558290141062823570360440376474614588021684714464523104852226707 : Int) * 953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 * 1078179776479 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) / q11EdgeS003G001082P06LogDown)) = N3.frac (-18683039514815924690442024290018753339700676620190965048314400355630630807411469054443277818805143558290141062823570360440376474614588021684714464523104852226707) (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18683039514815924690442024290018753339700676620190965048314400355630630807411469054443277818805143558290141062823570360440376474614588021684714464523104852226707 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000) * (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Int) = (6272558733811823752433691802693054348617871203696090313593152677902210997417648067609362818879395340314860150091274951921275686302023888844864398975601232470428464785669 : Int) * 953611400861757016770353304022934094268219099290616877824059678949470496942250609141988127627880856106571190401347929374612255991578820712246426153779200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) / q11EdgeS003G001082P06LogDown)) + ((q11EdgeS003G001082P06LogK : Rat) * L2.hi)) = N3.frac (6272558733811823752433691802693054348617871203696090313593152677902210997417648067609362818879395340314860150091274951921275686302023888844864398975601232470428464785669) (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740581885626 : Int) * 9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 ≤ (6272558733803186406835359708178919590566767159670563527083723922592178447916868681159131969547120487426392801687047607198973217248751715875431098717312931825183304374011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7208398590173682336751275510170098928889075960949541947588265036785041955768941265740944739263672819651501765806129703888817903994454374672830878474209661847295320129536 rfl
  have hInt115 : (6272558733803186406835359708178919590566767159670563527083723922592178447916868681159131969547120487426392801687047607198973217248751715875431098717312931825183304374011 : Int) * 1099511627776 < ((740581885626 : Int)+1) * 9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104212746366913530146705974428866835449001180560388499912317765455880865932724839161283069602351165764232515457033668910129908423307546345200626933790338152704679870463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogK : Rat) * L2.lo))) = N3.frac (740581885626) 1099511627776 := root129_rdn_cert (740581885626 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740581885628 : Int)-1) * 9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 < (6272558733811823752433691802693054348617871203696090313593152677902210997417648067609362818879395340314860150091274951921275686302023888844864398975601232470428464785669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7392649172119076379713081690560462004994323550312059422923174279689358510627154721139243122827318455994291319732036770477022652362927912905130051016587100655617147142143 rfl
  have hInt119 : (6272558733811823752433691802693054348617871203696090313593152677902210997417648067609362818879395340314860150091274951921275686302023888844864398975601232470428464785669 : Int) * 1099511627776 ≤ (740581885628 : Int) * 9312611336540595866897981484598965764338077141509930447500582802240922821701666104902227808866023985415734281263163372798947812417761921018031505408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1919962164421519487184899794038503759343753591197871024577408522551564311074511383762984686038705529421442961531126602321925160054834008112901454391412899344382852857856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) / q11EdgeS003G001082P06LogDown)) + ((q11EdgeS003G001082P06LogK : Rat) * L2.hi))) = N3.frac (740581885628) 1099511627776 := root129_rup_cert (740581885628 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082P06LogPositive.lo = N3.frac (370290942813) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082P06LogPositive.hi = N3.frac (185145471407) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740581885626 : Int) * 549755813888 = (370290942813 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogK : Rat) * L2.lo))) = q11EdgeS003G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740581885628 : Int) * 274877906944 = (185145471407 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082P06LogY * q11EdgeS003G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P06LogY) * q11EdgeS003G001082P06LogP6) / ((1 : Rat) - (q11EdgeS003G001082P06LogY ^ 2))))) + ((q11EdgeS003G001082P06LogUp - q11EdgeS003G001082P06LogDown) / q11EdgeS003G001082P06LogDown)) + ((q11EdgeS003G001082P06LogK : Rat) * L2.hi))) = q11EdgeS003G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082P06LogValue : QI := ⟨((370290942813 : Rat) / 549755813888), ((185145471407 : Rat) / 274877906944)⟩
theorem q11EdgeS003G001082P06LogValue_exact : logI q11EdgeS003G001082P06LogArgument = q11EdgeS003G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P06LogArgument q11EdgeS003G001082P06LogK q11EdgeS003G001082P06LogPositive q11EdgeS003G001082P06LogValue q11EdgeS003G001082P06LogK_exact q11EdgeS003G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06LogArgument = N3.frac (49890211773203721893320176473221450160419921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (49890211773203721893320176473221450160419921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49890211773203721893320176473221450160419920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P06LogPositive.lo = N3.frac (370290942813) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082P06LogPositive.hi = N3.frac (185145471407) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G001082P06LogValue.lo = N3.frac (370290942813) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082P06LogValue.hi = N3.frac (185145471407) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (370290942813 : Int) * 549755813888 = (370290942813 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082P06LogPositive.lo = q11EdgeS003G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185145471407 : Int) * 274877906944 = (185145471407 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G001082P06LogPositive.hi = q11EdgeS003G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P06AtanMagnitude : Rat := ((6981766293054155377161 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082P06AtanReduced : Rat := ((1070117377850000000000 : Rat) / 6981766293054155377161)
def q11EdgeS003G001082P06AtanRatio : Rat := ((-2701296781654155377161 : Rat) / 28997182550066621508644)
def q11EdgeS003G001082P06AtanDown : Rat := ((-12803430197 : Rat) / 137438953472)
def q11EdgeS003G001082P06AtanUp : Rat := ((-102427441575 : Rat) / 1099511627776)
def q11EdgeS003G001082P06AtanIndex : Nat := 1
theorem q11EdgeS003G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P06AtanArgument = q11EdgeS003G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P06AtanArgument = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (6981766293054155377161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6981766293054155377161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P06AtanMagnitude = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6981766293054155377161 : Int) * 1070117377850000000000 = (6981766293054155377161 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P06AtanArgument = q11EdgeS003G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P06AtanMagnitude = q11EdgeS003G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P06AtanMagnitude = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (6981766293054155377161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5911648915204155377160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (6981766293054155377161 : Int) = (1070117377850000000000 : Int) * 1 * (6981766293054155377161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P06AtanMagnitude) = N3.frac (1070117377850000000000) (6981766293054155377161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P06AtanReduced = N3.frac (1070117377850000000000) (6981766293054155377161) := rfl
  have hInt14 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 6981766293054155377161 = (1070117377850000000000 : Int) * 6981766293054155377161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P06AtanMagnitude) = q11EdgeS003G001082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P06AtanIndex_exact : atIdx q11EdgeS003G001082P06AtanReduced = q11EdgeS003G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P06AtanReduced = N3.frac (1070117377850000000000) (6981766293054155377161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6981766293054155377161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6981766293054155377160 rfl
  have hInt12 : (1 : Int) * 6981766293054155377161 ≤ (1070117377850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1579172729745844622839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6981766293054155377161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6981766293054155377160 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1070117377850000000000 : Int) * 8 < (3 : Int) * 6981766293054155377161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12384359856362466131482 rfl
  have hBridge25 : q11EdgeS003G001082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G001082P06AtanIndex]
theorem q11EdgeS003G001082P06AtanRatio_exact : (q11EdgeS003G001082P06AtanReduced - (q11EdgeS003G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P06AtanReduced * ((q11EdgeS003G001082P06AtanIndex : Rat) / 4)) = q11EdgeS003G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P06AtanReduced = N3.frac (1070117377850000000000) (6981766293054155377161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G001082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G001082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27927065172216621508644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 4 - (1 : Int) * 6981766293054155377161) * (27927065172216621508644 : Int) = (-2701296781654155377161 : Int) * 6981766293054155377161 * 4 := rfl
  have hBridge16 : (q11EdgeS003G001082P06AtanReduced - ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2701296781654155377161) (27927065172216621508644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (1 : Int) * (6981766293054155377161 : Int) = (267529344462500000000 : Int) * 6981766293054155377161 * 4 := rfl
  have hBridge22 : (q11EdgeS003G001082P06AtanReduced * ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (267529344462500000000) (6981766293054155377161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6981766293054155377161 + (267529344462500000000 : Int) * 1) * (6981766293054155377161 : Int) = (7249295637516655377161 : Int) * 1 * 6981766293054155377161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P06AtanReduced * ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7249295637516655377161) (6981766293054155377161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27927065172216621508644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6981766293054155377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28997182550066621508644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7249295637516655377161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2701296781654155377161 : Int) * 6981766293054155377161 * (28997182550066621508644 : Int) = (-2701296781654155377161 : Int) * 27927065172216621508644 * (7249295637516655377161 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P06AtanReduced - ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P06AtanReduced * ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2701296781654155377161) (28997182550066621508644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P06AtanRatio = N3.frac (-2701296781654155377161) (28997182550066621508644) := rfl
  have hInt35 : (28997182550066621508644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28997182550066621508644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2701296781654155377161 : Int) * 28997182550066621508644 = (-2701296781654155377161 : Int) * 28997182550066621508644 := rfl
  have hBridge38 : ((q11EdgeS003G001082P06AtanReduced - ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P06AtanReduced * ((q11EdgeS003G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P06AtanDown_exact : rdn q11EdgeS003G001082P06AtanRatio = q11EdgeS003G001082P06AtanDown := by
  have hBridge1 : q11EdgeS003G001082P06AtanRatio = N3.frac (-2701296781654155377161) (28997182550066621508644) := rfl
  have hInt2 : 0 < (28997182550066621508644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102427441576 : Int) * 28997182550066621508644 ≤ (-2701296781654155377161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12925136867623965359008 rfl
  have hInt4 : (-2701296781654155377161 : Int) * 1099511627776 < ((-102427441576 : Int)+1) * 28997182550066621508644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16072045682442656149635 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P06AtanRatio) = N3.frac (-102427441576) 1099511627776 := root129_rdn_cert (-102427441576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102427441576 : Int) * 137438953472 = (-12803430197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P06AtanRatio) = q11EdgeS003G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P06AtanUp_exact : rup q11EdgeS003G001082P06AtanRatio = q11EdgeS003G001082P06AtanUp := by
  have hBridge1 : q11EdgeS003G001082P06AtanRatio = N3.frac (-2701296781654155377161) (28997182550066621508644) := rfl
  have hInt2 : 0 < (28997182550066621508644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102427441575 : Int)-1) * 28997182550066621508644 < (-2701296781654155377161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12925136867623965359007 rfl
  have hInt4 : (-2701296781654155377161 : Int) * 1099511627776 ≤ (-102427441575 : Int) * 28997182550066621508644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16072045682442656149636 rfl
  have hBridge5 : (rup q11EdgeS003G001082P06AtanRatio) = N3.frac (-102427441575) 1099511627776 := root129_rup_cert (-102427441575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P06AtanUp = N3.frac (-102427441575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102427441575 : Int) * 1099511627776 = (-102427441575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P06AtanRatio) = q11EdgeS003G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P06AtanH0 : Rat := ((8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G001082P06AtanH1 : Rat := ((146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G001082P06AtanH2 : Rat := ((4642051555804186651502413578567587336458857815297914726199389470307597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G001082P06AtanH3 : Rat := ((35087642153601669581902844968792342315598379535 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G001082P06AtanH4 : Rat := ((206308774822979326273343 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P06AtanP1 : Rat := ((163927824809451458809 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G001082P06AtanP2 : Rat := ((26872331746758209207581667400018223698481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G001082P06AtanP3 : Rat := ((4405122890804040423548462638850121551186611761264340807369129 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G001082P06AtanP4 : Rat := ((722122213507829107234587570724707607347990491871843732491761986541986326401707361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G001082P06AtanP5 : Rat := ((118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G001082P06AtanP6 : Rat := ((19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G001082P06AtanH6_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 6 0 = q11EdgeS003G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P06AtanH5_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 5 1 = q11EdgeS003G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-163927824809451458809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH6)) = q11EdgeS003G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 5 0 q11EdgeS003G001082P06AtanH6 q11EdgeS003G001082P06AtanH5 q11EdgeS003G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9754764b4f92968a : q11EdgeS003G001082P06AtanH4 = N3.frac (206308774822979326273343) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanH4_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 4 2 = q11EdgeS003G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH4 = N3.frac (206308774822979326273343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9754764b4f92968a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-163927824809451458809 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-163927824809451458809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH5) = N3.frac (-163927824809451458809) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-163927824809451458809 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206308774822979326273343 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH5)) = N3.frac (206308774822979326273343) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206308774822979326273343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206308774822979326273343 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH5)) = q11EdgeS003G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 4 1 q11EdgeS003G001082P06AtanH5 q11EdgeS003G001082P06AtanH4 q11EdgeS003G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9adc1ad94f5cce0d : q11EdgeS003G001082P06AtanH3 = N3.frac (35087642153601669581902844968792342315598379535) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanH3_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 3 3 = q11EdgeS003G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH3 = N3.frac (35087642153601669581902844968792342315598379535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9adc1ad94f5cce0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH4 = N3.frac (206308774822979326273343) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9754764b4f92968a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-163927824809451458809 : Int) * (206308774822979326273343 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-33819748695833924898533253583237472839228487 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH4) = N3.frac (-33819748695833924898533253583237472839228487) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-33819748695833924898533253583237472839228487 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35087642153601669581902844968792342315598379535 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH4)) = N3.frac (35087642153601669581902844968792342315598379535) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35087642153601669581902844968792342315598379535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35087642153601669581902844968792342315598379535 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH4)) = q11EdgeS003G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 3 2 q11EdgeS003G001082P06AtanH4 q11EdgeS003G001082P06AtanH3 q11EdgeS003G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_806b96756044eb95 : q11EdgeS003G001082P06AtanH2 = N3.frac (4642051555804186651502413578567587336458857815297914726199389470307597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanH2_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 2 4 = q11EdgeS003G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH2 = N3.frac (4642051555804186651502413578567587336458857815297914726199389470307597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_806b96756044eb95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH3 = N3.frac (35087642153601669581902844968792342315598379535) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9adc1ad94f5cce0d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-163927824809451458809 : Int) * (35087642153601669581902844968792342315598379535 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5751840855932338584729357051712735549755491181447891230362201073815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH3) = N3.frac (-5751840855932338584729357051712735549755491181447891230362201073815) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5751840855932338584729357051712735549755491181447891230362201073815 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4642051555804186651502413578567587336458857815297914726199389470307597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH3)) = N3.frac (4642051555804186651502413578567587336458857815297914726199389470307597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4642051555804186651502413578567587336458857815297914726199389470307597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4642051555804186651502413578567587336458857815297914726199389470307597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH3)) = q11EdgeS003G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 2 3 q11EdgeS003G001082P06AtanH3 q11EdgeS003G001082P06AtanH2 q11EdgeS003G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5445a0023d072a16 : q11EdgeS003G001082P06AtanH1 = N3.frac (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanH1_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 1 5 = q11EdgeS003G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH1 = N3.frac (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5445a0023d072a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH2 = N3.frac (4642051555804186651502413578567587336458857815297914726199389470307597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_806b96756044eb95
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-163927824809451458809 : Int) * (4642051555804186651502413578567587336458857815297914726199389470307597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-760961414196310291582923944890991191751640133287318243606229458053816605824566181605271973 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH2) = N3.frac (-760961414196310291582923944890991191751640133287318243606229458053816605824566181605271973) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-760961414196310291582923944890991191751640133287318243606229458053816605824566181605271973 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH2)) = N3.frac (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH2)) = q11EdgeS003G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 1 4 q11EdgeS003G001082P06AtanH2 q11EdgeS003G001082P06AtanH1 q11EdgeS003G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_31c1661b126ed2c2 : q11EdgeS003G001082P06AtanH0 = N3.frac (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanH0_exact : hsum (-q11EdgeS003G001082P06AtanDown ^ 2) 0 6 = q11EdgeS003G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge8 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (-163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P06AtanH0 = N3.frac (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_31c1661b126ed2c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P06AtanH1 = N3.frac (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5445a0023d072a16
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-163927824809451458809 : Int) * (146287573127449404060920499187160994809151234534472454849190159229715583470841302296008726107 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-23980603659436344951445647467194857391159423135560865848398019541645152218005656917344014013766125653504873426563 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH1) = N3.frac (-23980603659436344951445647467194857391159423135560865848398019541645152218005656917344014013766125653504873426563) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-23980603659436344951445647467194857391159423135560865848398019541645152218005656917344014013766125653504873426563 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH1)) = N3.frac (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P06AtanDown ^ 2)) * q11EdgeS003G001082P06AtanH1)) = q11EdgeS003G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P06AtanDown ^ 2) 0 5 q11EdgeS003G001082P06AtanH1 q11EdgeS003G001082P06AtanH0 q11EdgeS003G001082P06AtanH1_exact hBridge33
theorem q11EdgeS003G001082P06AtanP0_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_60131b98e538015e : q11EdgeS003G001082P06AtanP1 = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP1_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP1 = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60131b98e538015e
  have hBridge2 : q11EdgeS003G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP0 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163927824809451458809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (163927824809451458809 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP0 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 0 q11EdgeS003G001082P06AtanP0 q11EdgeS003G001082P06AtanP1 q11EdgeS003G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_439ef0a6ac1d717e : q11EdgeS003G001082P06AtanP2 = N3.frac (26872331746758209207581667400018223698481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP2_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP2 = N3.frac (26872331746758209207581667400018223698481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_439ef0a6ac1d717e
  have hBridge2 : q11EdgeS003G001082P06AtanP1 = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60131b98e538015e
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163927824809451458809 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (26872331746758209207581667400018223698481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP1 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (26872331746758209207581667400018223698481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26872331746758209207581667400018223698481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (26872331746758209207581667400018223698481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP1 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 1 q11EdgeS003G001082P06AtanP1 q11EdgeS003G001082P06AtanP2 q11EdgeS003G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6c674791d5668d7 : q11EdgeS003G001082P06AtanP3 = N3.frac (4405122890804040423548462638850121551186611761264340807369129) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP3_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP3 = N3.frac (4405122890804040423548462638850121551186611761264340807369129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6c674791d5668d7
  have hBridge2 : q11EdgeS003G001082P06AtanP2 = N3.frac (26872331746758209207581667400018223698481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_439ef0a6ac1d717e
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26872331746758209207581667400018223698481 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4405122890804040423548462638850121551186611761264340807369129 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP2 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (4405122890804040423548462638850121551186611761264340807369129) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4405122890804040423548462638850121551186611761264340807369129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4405122890804040423548462638850121551186611761264340807369129 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP2 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 2 q11EdgeS003G001082P06AtanP2 q11EdgeS003G001082P06AtanP3 q11EdgeS003G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2bdd022fda673376 : q11EdgeS003G001082P06AtanP4 = N3.frac (722122213507829107234587570724707607347990491871843732491761986541986326401707361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP4_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP4 = N3.frac (722122213507829107234587570724707607347990491871843732491761986541986326401707361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bdd022fda673376
  have hBridge2 : q11EdgeS003G001082P06AtanP3 = N3.frac (4405122890804040423548462638850121551186611761264340807369129) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6c674791d5668d7
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4405122890804040423548462638850121551186611761264340807369129 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (722122213507829107234587570724707607347990491871843732491761986541986326401707361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP3 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (722122213507829107234587570724707607347990491871843732491761986541986326401707361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (722122213507829107234587570724707607347990491871843732491761986541986326401707361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (722122213507829107234587570724707607347990491871843732491761986541986326401707361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP3 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 3 q11EdgeS003G001082P06AtanP3 q11EdgeS003G001082P06AtanP4 q11EdgeS003G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37db5a398ecc2052 : q11EdgeS003G001082P06AtanP5 = N3.frac (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP5_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP5 = N3.frac (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37db5a398ecc2052
  have hBridge2 : q11EdgeS003G001082P06AtanP4 = N3.frac (722122213507829107234587570724707607347990491871843732491761986541986326401707361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bdd022fda673376
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (722122213507829107234587570724707607347990491871843732491761986541986326401707361 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP4 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP4 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 4 q11EdgeS003G001082P06AtanP4 q11EdgeS003G001082P06AtanP5 q11EdgeS003G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb3fb957338e2857 : q11EdgeS003G001082P06AtanP6 = N3.frac (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanP6_exact : (q11EdgeS003G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P06AtanP6 = N3.frac (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bb3fb957338e2857
  have hBridge2 : q11EdgeS003G001082P06AtanP5 = N3.frac (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37db5a398ecc2052
  have hBridge3 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12803430197 : Int) * (-12803430197 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (163927824809451458809 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P06AtanDown ^ 2) = (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanDown) := pow_two q11EdgeS003G001082P06AtanDown
  have hBridge10 : (q11EdgeS003G001082P06AtanDown ^ 2) = N3.frac (163927824809451458809) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118375923706924711675125034000056426013376526213051901295738006717685395706008294807905319109763593049 : Int) * (163927824809451458809 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P06AtanP5 * (q11EdgeS003G001082P06AtanDown ^ 2)) = N3.frac (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P06AtanP5 * (q11EdgeS003G001082P06AtanDown ^ 2)) = q11EdgeS003G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P06AtanDown ^ 2) 5 q11EdgeS003G001082P06AtanP5 q11EdgeS003G001082P06AtanP6 q11EdgeS003G001082P06AtanP5_exact hBridge19
def q11EdgeS003G001082P06AtanSeries : QI := ⟨((-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733 : Rat) / (45045 * 2 ^ 481)), ((-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G001082P06AtanShifted : QI := ⟨((4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G001082P06AtanPositive : QI := ⟨((38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G001082P06AtanValue : QI := ⟨((389971153711 : Rat) / 274877906944), ((779942307423 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_941a4b0d8f7952e8 : q11EdgeS003G001082P06AtanSeries.lo = N3.frac (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3098e9cb93ab5203 : q11EdgeS003G001082P06AtanSeries.hi = N3.frac (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanSeries_exact : atser q11EdgeS003G001082P06AtanRatio = q11EdgeS003G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P06AtanRatio q11EdgeS003G001082P06AtanDown q11EdgeS003G001082P06AtanUp q11EdgeS003G001082P06AtanH0 q11EdgeS003G001082P06AtanP6 q11EdgeS003G001082P06AtanSeries
    q11EdgeS003G001082P06AtanDown_exact q11EdgeS003G001082P06AtanUp_exact q11EdgeS003G001082P06AtanH0_exact q11EdgeS003G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06AtanDown = N3.frac (-12803430197) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G001082P06AtanUp = N3.frac (-102427441575) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P06AtanH0 = N3.frac (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_31c1661b126ed2c2
  have hBridge7 : q11EdgeS003G001082P06AtanP6 = N3.frac (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bb3fb957338e2857
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12803430197 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12803430196 rfl
  have hBridge11 : q11EdgeS003G001082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12803430197 : Int) * (8309024246835367760916893826836859209662142369598983366600383514010077622332643437842814224095134795696285531017597 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-106384011949537129277723634829965932197625827782636758416432071515057600392087728570910580176240773844003247808564881568176609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) = N3.frac (-106384011949537129277723634829965932197625827782636758416432071515057600392087728570910580176240773844003247808564881568176609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G001082P06AtanDown) = N3.frac (12803430197) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12803430197) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12803430197 : Int) * (19405107683085745849163736592116938642411207459626963869424801755193756106561168867953255678202663941892900964630462218641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) = N3.frac (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat)) = N3.frac (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-106384011949537129277723634829965932197625827782636758416432071515057600392087728570910580176240773844003247808564881568176609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) - (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat))) = N3.frac (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-106384011949537129277723634829965932197625827782636758416432071515057600392087728570910580176240773844003247808564881568176609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (248451941685656744545450392280863884369443838479819527561221471813186338520598419311569019334761702199474621550480088916215795702277 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-26123983201871433113130491029821214284107343649729543087603720433861764188239486485975441613969342099513554180316693594955949435571690982065320727123 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) + (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat))) = N3.frac (-26123983201871433113130491029821214284107343649729543087603720433861764188239486485975441613969342099513554180316693594955949435571690982065320727123) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-102427441575 : Int) * 137438953472 - (-12803430197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G001082P06AtanUp - q11EdgeS003G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-26123983201871433113130491029821214284107343649729543087603720433861764188239486485975441613969342099513554180316693594955949435571690982065320727123 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) + (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P06AtanUp - q11EdgeS003G001082P06AtanDown)) = N3.frac (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G001082P06AtanSeries.lo = N3.frac (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_941a4b0d8f7952e8
  have hBridge53 : q11EdgeS003G001082P06AtanSeries.hi = N3.frac (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3098e9cb93ab5203
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) - (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat))) = q11EdgeS003G001082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G001082P06AtanDown * q11EdgeS003G001082P06AtanH0) + (((-q11EdgeS003G001082P06AtanDown) * q11EdgeS003G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P06AtanUp - q11EdgeS003G001082P06AtanDown)) = q11EdgeS003G001082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1e0ca216f2374b0d : q11EdgeS003G001082P06AtanShifted.lo = N3.frac (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45f348f1ad5f70e6 : q11EdgeS003G001082P06AtanShifted.hi = N3.frac (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanShifted_exact : atanS q11EdgeS003G001082P06AtanReduced = q11EdgeS003G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P06AtanReduced q11EdgeS003G001082P06AtanRatio q11EdgeS003G001082P06AtanIndex q11EdgeS003G001082P06AtanSeries q11EdgeS003G001082P06AtanShifted
    q11EdgeS003G001082P06AtanIndex_exact q11EdgeS003G001082P06AtanRatio_exact q11EdgeS003G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082P06AtanSeries.lo = N3.frac (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_941a4b0d8f7952e8
  have hBridge9 : q11EdgeS003G001082P06AtanSeries.hi = N3.frac (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3098e9cb93ab5203
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-26123983201873154885086372631060914255325850036448223333404385583187763453039151867301389361015171272817544078912935954083294262587880357529537506733 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G001082P06AtanSeries.lo) = N3.frac (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-26123983201615648344881306558065008886245506429026732344696218543038485078691893542748347790092558694205730119295720565379744279438752965421875827283 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G001082P06AtanSeries.hi) = N3.frac (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082P06AtanShifted.lo = N3.frac (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e0ca216f2374b0d
  have hBridge21 : q11EdgeS003G001082P06AtanShifted.hi = N3.frac (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45f348f1ad5f70e6
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G001082P06AtanSeries.lo) = q11EdgeS003G001082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G001082P06AtanSeries.hi) = q11EdgeS003G001082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_22b175158ac110e3 : q11EdgeS003G001082P06AtanPositive.lo = N3.frac (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_019a7c48bc151a66 : q11EdgeS003G001082P06AtanPositive.hi = N3.frac (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P06AtanPositive_exact : atanP q11EdgeS003G001082P06AtanMagnitude = q11EdgeS003G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P06AtanMagnitude q11EdgeS003G001082P06AtanReduced q11EdgeS003G001082P06AtanShifted q11EdgeS003G001082P06AtanPositive
    q11EdgeS003G001082P06AtanReduced_exact q11EdgeS003G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06AtanMagnitude = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (6981766293054155377161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5911648915204155377160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P06AtanShifted.lo = N3.frac (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e0ca216f2374b0d
  have hBridge24 : q11EdgeS003G001082P06AtanShifted.hi = N3.frac (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45f348f1ad5f70e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4079189886272858477719823495548061529396565036120027071637263326333699597017606745470681818601243877116265534275709570796809666174027782798775056533284844545088541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P06AtanShifted.hi) = N3.frac (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4079189886248300740296161049831981736484016990362197053242988666843624211322238815483886292971899132620388200323073293400881512220610726007377628430038712338506723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P06AtanShifted.lo) = N3.frac (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P06AtanPositive.lo = N3.frac (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22b175158ac110e3
  have hBridge46 : q11EdgeS003G001082P06AtanPositive.hi = N3.frac (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_019a7c48bc151a66
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P06AtanShifted.hi) = q11EdgeS003G001082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P06AtanShifted.lo) = q11EdgeS003G001082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P06AtanValue_exact : atanI q11EdgeS003G001082P06AtanArgument = q11EdgeS003G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P06AtanArgument q11EdgeS003G001082P06AtanMagnitude q11EdgeS003G001082P06AtanPositive q11EdgeS003G001082P06AtanValue
    q11EdgeS003G001082P06AtanMagnitude_exact q11EdgeS003G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06AtanArgument = N3.frac (6981766293054155377161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (6981766293054155377161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6981766293054155377161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P06AtanPositive.lo = N3.frac (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22b175158ac110e3
  have hBridge10 : q11EdgeS003G001082P06AtanPositive.hi = N3.frac (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_019a7c48bc151a66
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1559884614844 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4686070453473946848874208038624843561835846649835466079182320424012125169330851335089737627769419698835884207240571472037772547379548817485749336928423523337109504 rfl
  have hInt13 : (38051102133120118121423486350320069952823036446694890323602967957404071037934390258281295986075704688288983759410234085822808921436087746092087589649464867158647779 : Int) * 1099511627776 < ((1559884614844 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22134906461691738816749275088212538991731201105662204188008751133285556634398462011452465972636272562076897338849318307687388826612139111977034663071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P06AtanPositive.lo) = N3.frac (1559884614844) 1099511627776 := root129_rdn_cert (1559884614844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1559884614846 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4866611534944829344780566489308280708867417728141389390762015751854321404501035418390466205013532722229720866078411366506872362110474056672455879050480458705928191 rfl
  have hInt17 : (38051102133144675858981253680611978174063701908086907254765077855671634774965713546054579920723695999517572111364898824523300983119954251782110824622669439012543517 : Int) * 1099511627776 ≤ (1559884614846 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21954365380220856320842916637529101844699630027356280876429055805443360399228277928151737395392159538683060680011478413218289011881213872790328120949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G001082P06AtanPositive.hi) = N3.frac (1559884614846) 1099511627776 := root129_rup_cert (1559884614846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P06AtanValue.lo = N3.frac (389971153711) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G001082P06AtanValue.hi = N3.frac (779942307423) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559884614844 : Int) * 274877906944 = (389971153711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P06AtanPositive.lo) = q11EdgeS003G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559884614846 : Int) * 549755813888 = (779942307423 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P06AtanPositive.hi) = q11EdgeS003G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P06 : EV := ⟨⟨((-10601116493 : Rat) / 17179869184), ((-678471455549 : Rat) / 1099511627776)⟩, ⟨((370290942813 : Rat) / 1099511627776), ((185145471407 : Rat) / 549755813888)⟩, ⟨((389971153711 : Rat) / 274877906944), ((779942307423 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G001082P06AtU_exact : edge q11EdgeS003G001082P06U q11EdgeS003G001082Y = q11EdgeS003G001082P06 := by
  refine q11Edge082_exact q11EdgeS003G001082P06U q11EdgeS003G001082Y q11EdgeS003G001082P06LogArgument q11EdgeS003G001082P06AtanArgument q11EdgeS003G001082P06LogValue q11EdgeS003G001082P06AtanValue q11EdgeS003G001082P06
    q11EdgeS003G001082P06LogArgument_exact q11EdgeS003G001082P06AtanArgument_exact q11EdgeS003G001082P06LogValue_exact q11EdgeS003G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P06U = N3.frac (6981766293054155377161) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (6981766293054155377161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6981766293054155377161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P06LogValue.lo = N3.frac (370290942813) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082P06LogValue.hi = N3.frac (185145471407) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (370290942813 : Int) * (1099511627776 : Int) = (370290942813 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) = N3.frac (370290942813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185145471407 : Int) * (549755813888 : Int) = (185145471407 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) = N3.frac (185145471407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P06AtanValue.lo = N3.frac (389971153711) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G001082P06AtanValue.hi = N3.frac (779942307423) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((370290942813 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729220684963 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-729220684963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6981766293054155377161 : Int) * (-729220684963 : Int) * (5545578087491761588190650040320000 : Int) = (-5091248398472536573386774026330043 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5091248398472536573386774026330043) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (389971153711 : Int) * (2166241440426469370386972672 : Int) = (652054544447429088595859375 : Int) * 1008734777768361089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.lo) = N3.frac (652054544447429088595859375) (2166241440426469370386972672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5091248398472536573386774026330043 : Int) * 2166241440426469370386972672 + (652054544447429088595859375 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (-3421988764687118106581374026330043 : Int) * 5545578087491761588190650040320000 * 2166241440426469370386972672 := rfl
  have hBridge57 : ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.lo)) = N3.frac (-3421988764687118106581374026330043) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185145471407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364610342481 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-364610342481) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6981766293054155377161 : Int) * (-364610342481 : Int) * (2772789043745880794095325020160000 : Int) = (-2545624199232777403546859935476441 : Int) * 5043673888841805445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2545624199232777403546859935476441) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (779942307423 : Int) * (4332482880852938740773945344 : Int) = (1304109088896530235594609375 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.hi) = N3.frac (1304109088896530235594609375) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2545624199232777403546859935476441 : Int) * 4332482880852938740773945344 + (1304109088896530235594609375 : Int) * 2772789043745880794095325020160000) * (2772789043745880794095325020160000 : Int) = (-1710994382338998052766309935476441 : Int) * 2772789043745880794095325020160000 * 4332482880852938740773945344 := rfl
  have hBridge77 : ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.hi)) = N3.frac (-1710994382338998052766309935476441) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-678471455552 : Int) * 5545578087491761588190650040320000 ≤ (-3421988764687118106581374026330043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5495232842623932640125225514565632 rfl
  have hInt80 : (-3421988764687118106581374026330043 : Int) * 1099511627776 < ((-678471455552 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50345244867828948065424525754367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.lo))) = N3.frac (-678471455552) 1099511627776 := root129_rdn_cert (-678471455552 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772789043745880794095325020160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-678471455549 : Int)-1) * 2772789043745880794095325020160000 < (-1710994382338998052766309935476441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216911444665234989665119878774783 rfl
  have hInt84 : (-1710994382338998052766309935476441 : Int) * 1099511627776 ≤ (-678471455549 : Int) * 2772789043745880794095325020160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555877599080645804430205141385216 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.hi))) = N3.frac (-678471455549) 1099511627776 := root129_rup_cert (-678471455549 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P06.g.lo = N3.frac (-10601116493) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-678471455552 : Int) * 17179869184 = (-10601116493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.lo))) = q11EdgeS003G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P06.g.hi = N3.frac (-678471455549) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-678471455549 : Int) * 1099511627776 = (-678471455549 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P06AtanValue.hi))) = q11EdgeS003G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P06.l.lo = N3.frac (370290942813) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (370290942813 : Int) * 1099511627776 = (370290942813 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.lo) = q11EdgeS003G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P06.l.hi = N3.frac (185145471407) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185145471407 : Int) * 549755813888 = (185145471407 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P06LogValue.hi) = q11EdgeS003G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P06.a.lo = N3.frac (389971153711) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (389971153711 : Int) * 274877906944 = (389971153711 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G001082P06AtanValue.lo = q11EdgeS003G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P06.a.hi = N3.frac (779942307423) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (779942307423 : Int) * 549755813888 = (779942307423 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G001082P06AtanValue.hi = q11EdgeS003G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P06_exact : edge (q11EdgeS003G001082X - pinnedEdge 6) q11EdgeS003G001082Y = q11EdgeS003G001082P06 := by
  rw [q11EdgeS003G001082P06U_exact]
  exact q11EdgeS003G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
