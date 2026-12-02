/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P06U : Rat := ((1751504916454922466849 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082P06LogArgument : Rat := ((3104785716952294546527320510211979503988801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082P06AtanArgument : Rat := ((1751504916454922466849 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082P06U_exact : q11EdgeS002G007082X - pinnedEdge 6 = q11EdgeS002G007082P06U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (32 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (1751504916454922466849 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 6) = N3.frac (1751504916454922466849) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P06U = N3.frac (1751504916454922466849) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1751504916454922466849 : Int) * 1255646916662387005000 = (1751504916454922466849 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 6) = q11EdgeS002G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P06LogArgument_exact : q11EdgeS002G007082P06U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P06LogArgument := by
  have hBridge1 : q11EdgeS002G007082P06U = N3.frac (1751504916454922466849) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1751504916454922466849 : Int) * (1751504916454922466849 : Int) * (1576649179323759456492209704392870025000000 : Int) = (3067769472365764930376695510211979503988801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082P06U * q11EdgeS002G007082P06U) = N3.frac (3067769472365764930376695510211979503988801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06U ^ 2) = (q11EdgeS002G007082P06U * q11EdgeS002G007082P06U) := pow_two q11EdgeS002G007082P06U
  have hBridge8 : (q11EdgeS002G007082P06U ^ 2) = N3.frac (3067769472365764930376695510211979503988801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3067769472365764930376695510211979503988801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P06U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P06LogArgument = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 = (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P06U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P06AtanArgument_exact : q11EdgeS002G007082P06U / q11EdgeS002G007082Y = q11EdgeS002G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P06U = N3.frac (1751504916454922466849) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1751504916454922466849 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (1751504916454922466849 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P06U / q11EdgeS002G007082Y) = N3.frac (1751504916454922466849) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P06AtanArgument = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1751504916454922466849 : Int) * 192396061775000000000 = (1751504916454922466849 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P06U / q11EdgeS002G007082Y) = q11EdgeS002G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P06LogK : Int := 1
def q11EdgeS002G007082P06LogDown : Rat := ((270648984751 : Rat) / 274877906944)
def q11EdgeS002G007082P06LogUp : Rat := ((1082595939005 : Rat) / 1099511627776)
def q11EdgeS002G007082P06LogY : Rat := ((-4228922193 : Rat) / 545526891695)
theorem q11EdgeS002G007082P06LogK_exact : logRed q11EdgeS002G007082P06LogArgument = q11EdgeS002G007082P06LogK := by
  have hBridge1 : q11EdgeS002G007082P06LogArgument = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-385502751539635809589709484065506575548799 : Int) * 3104785716952294546527320510211979503988801 + (759143792114511008719631282824171671301045 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P06LogArgument.num = (3104785716952294546527320510211979503988801 : Int) ∧ q11EdgeS002G007082P06LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-385502751539635809589709484065506575548799) (759143792114511008719631282824171671301045) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3104785716952294546527320510211979503988801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3104785716952294546527320510211979503988801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3104785716952294546527320510211979503988801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3104785716952294546527320510211979503988801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P06LogArgument / pow2z (1 : Int)) = N3.frac (3104785716952294546527320510211979503988801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3153298358647518912984419408785740050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3153298358647518912984419408785740049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3104785716952294546527320510211979503988801 : Int) * 3 ≤ (4 : Int) * 3153298358647518912984419408785740050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3298836283733192012355716104507021688033597 rfl
  have hBridge42 : (q11EdgeS002G007082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3153298358647518912984419408785740050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3153298358647518912984419408785740049999999 rfl
  have hInt45 : (2 : Int) * 3153298358647518912984419408785740050000000 ≤ (3104785716952294546527320510211979503988801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007760433561845813613122713064458411966403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3104785716952294546527320510211979503988801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G007082P06LogDown_exact : rdn (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK) = q11EdgeS002G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogArgument = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104785716952294546527320510211979503988801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK) = N3.frac (3104785716952294546527320510211979503988801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3153298358647518912984419408785740050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082595939004 : Int) * 3153298358647518912984419408785740050000000 ≤ (3104785716952294546527320510211979503988801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2109873533245044362683638371075762184536576 rfl
  have hInt18 : (3104785716952294546527320510211979503988801 : Int) * 1099511627776 < ((1082595939004 : Int)+1) * 3153298358647518912984419408785740050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043424825402474550300781037709977865463423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK)) = N3.frac (1082595939004) 1099511627776 := root129_rdn_cert (1082595939004 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P06LogDown = N3.frac (270648984751) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082595939004 : Int) * 274877906944 = (270648984751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK)) = q11EdgeS002G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P06LogUp_exact : rup (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK) = q11EdgeS002G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogArgument = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104785716952294546527320510211979503988801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (3104785716952294546527320510211979503988801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK) = N3.frac (3104785716952294546527320510211979503988801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3153298358647518912984419408785740050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082595939005 : Int)-1) * 3153298358647518912984419408785740050000000 < (3104785716952294546527320510211979503988801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2109873533245044362683638371075762184536575 rfl
  have hInt18 : (3104785716952294546527320510211979503988801 : Int) * 1099511627776 ≤ (1082595939005 : Int) * 3153298358647518912984419408785740050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043424825402474550300781037709977865463424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK)) = N3.frac (1082595939005) 1099511627776 := root129_rup_cert (1082595939005 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P06LogUp = N3.frac (1082595939005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082595939005 : Int) * 1099511627776 = (1082595939005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P06LogArgument / pow2z q11EdgeS002G007082P06LogK)) = q11EdgeS002G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P06LogY_exact : logCoordinate q11EdgeS002G007082P06LogDown = q11EdgeS002G007082P06LogY := by
  have hBridge1 : q11EdgeS002G007082P06LogDown = N3.frac (270648984751) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270648984751 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4228922193 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P06LogDown - (1 : Rat)) = N3.frac (-4228922193) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270648984751 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545526891695 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P06LogDown + (1 : Rat)) = N3.frac (545526891695) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4228922193 : Int) * 274877906944 * (545526891695 : Int) = (-4228922193 : Int) * 274877906944 * (545526891695 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P06LogDown - (1 : Rat)) / (q11EdgeS002G007082P06LogDown + (1 : Rat))) = N3.frac (-4228922193) (545526891695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P06LogDown = ((q11EdgeS002G007082P06LogDown - (1 : Rat)) / (q11EdgeS002G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P06LogDown = N3.frac (-4228922193) (545526891695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt23 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4228922193 : Int) * 545526891695 = (-4228922193 : Int) * 545526891695 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P06LogDown = q11EdgeS002G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P06LogH0 : Rat := ((179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068 : Rat) / 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125)
def q11EdgeS002G007082P06LogH1 : Rat := ((603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421 : Rat) / 1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375)
def q11EdgeS002G007082P06LogH2 : Rat := ((405916164874970247068895337375180395372917717958341139744690158938809568 : Rat) / 2029493706547897210031594595462304587009037095936337367821040152578078125)
def q11EdgeS002G007082P06LogH3 : Rat := ((974266209456665530898217535262268294512698210807 : Rat) / 6819544709493966862154653145568846926777029098125)
def q11EdgeS002G007082P06LogH4 : Rat := ((3273756439232720891066516 : Rat) / 29462359366678417737329475)
def q11EdgeS002G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P06LogP1 : Rat := ((17883782914447929249 : Rat) / 297599589562408259973025)
def q11EdgeS002G007082P06LogP2 : Rat := ((319829691331099670296094743784109704001 : Rat) / 88565515707713855352657833059335674373727650625)
def q11EdgeS002G007082P06LogP3 : Rat := ((5719764769360275273918173785471346155330744916760780225249 : Rat) / 26357061123998665065345384356653306324792689557614771010662859124390625)
def q11EdgeS002G007082P06LogP4 : Rat := ((102291031456946491591630712492574598680461233155635131534792361394535835408001 : Rat) / 7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625)
def q11EdgeS002G007082P06LogP5 : Rat := ((1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249 : Rat) / 2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625)
def q11EdgeS002G007082P06LogP6 : Rat := ((32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001 : Rat) / 694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625)
theorem q11EdgeS002G007082P06LogH6_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 6 0 = q11EdgeS002G007082P06LogH6 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P06LogH5_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 5 1 = q11EdgeS002G007082P06LogH5 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297599589562408259973025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH6)) = q11EdgeS002G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 5 0 q11EdgeS002G007082P06LogH6 q11EdgeS002G007082P06LogH5 q11EdgeS002G007082P06LogH6_exact hBridge32
theorem q11EdgeS002G007082P06LogH4_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 4 2 = q11EdgeS002G007082P06LogH4 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH4 = N3.frac (3273756439232720891066516) (29462359366678417737329475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3273595485186490859703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (1 : Int) * (3273595485186490859703275 : Int) = (17883782914447929249 : Int) * 297599589562408259973025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH5) = N3.frac (17883782914447929249) (3273595485186490859703275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3273595485186490859703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29462359366678417737329475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3273595485186490859703275 + (17883782914447929249 : Int) * 9) * (29462359366678417737329475 : Int) = (3273756439232720891066516 : Int) * 9 * 3273595485186490859703275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH5)) = N3.frac (3273756439232720891066516) (29462359366678417737329475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29462359366678417737329475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29462359366678417737329475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3273756439232720891066516 : Int) * 29462359366678417737329475 = (3273756439232720891066516 : Int) * 29462359366678417737329475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH5)) = q11EdgeS002G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 4 1 q11EdgeS002G007082P06LogH5 q11EdgeS002G007082P06LogH4 q11EdgeS002G007082P06LogH5_exact hBridge32
theorem q11EdgeS002G007082P06LogH3_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 3 3 = q11EdgeS002G007082P06LogH3 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH3 = N3.frac (974266209456665530898217535262268294512698210807) (6819544709493966862154653145568846926777029098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH4 = N3.frac (3273756439232720891066516) (29462359366678417737329475) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29462359366678417737329475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (974220672784852408879236163652692418111004156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (3273756439232720891066516 : Int) * (974220672784852408879236163652692418111004156875 : Int) = (6505238830446002711624515653696628813436276 : Int) * 297599589562408259973025 * 29462359366678417737329475 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH4) = N3.frac (6505238830446002711624515653696628813436276) (974220672784852408879236163652692418111004156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (974220672784852408879236163652692418111004156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6819544709493966862154653145568846926777029098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 974220672784852408879236163652692418111004156875 + (6505238830446002711624515653696628813436276 : Int) * 7) * (6819544709493966862154653145568846926777029098125 : Int) = (974266209456665530898217535262268294512698210807 : Int) * 7 * 974220672784852408879236163652692418111004156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH4)) = N3.frac (974266209456665530898217535262268294512698210807) (6819544709493966862154653145568846926777029098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6819544709493966862154653145568846926777029098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6819544709493966862154653145568846926777029098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (974266209456665530898217535262268294512698210807 : Int) * 6819544709493966862154653145568846926777029098125 = (974266209456665530898217535262268294512698210807 : Int) * 6819544709493966862154653145568846926777029098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH4)) = q11EdgeS002G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 3 2 q11EdgeS002G007082P06LogH4 q11EdgeS002G007082P06LogH3 q11EdgeS002G007082P06LogH4_exact hBridge32
theorem q11EdgeS002G007082P06LogH2_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 2 4 = q11EdgeS002G007082P06LogH2 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH2 = N3.frac (405916164874970247068895337375180395372917717958341139744690158938809568) (2029493706547897210031594595462304587009037095936337367821040152578078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH3 = N3.frac (974266209456665530898217535262268294512698210807) (6819544709493966862154653145568846926777029098125) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6819544709493966862154653145568846926777029098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (974266209456665530898217535262268294512698210807 : Int) * (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) = (17423565390805062576418282719477971110298771073666180482128423193943 : Int) * 297599589562408259973025 * 6819544709493966862154653145568846926777029098125 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH3) = N3.frac (17423565390805062576418282719477971110298771073666180482128423193943) (2029493706547897210031594595462304587009037095936337367821040152578078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2029493706547897210031594595462304587009037095936337367821040152578078125 + (17423565390805062576418282719477971110298771073666180482128423193943 : Int) * 5) * (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) = (405916164874970247068895337375180395372917717958341139744690158938809568 : Int) * 5 * 2029493706547897210031594595462304587009037095936337367821040152578078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH3)) = N3.frac (405916164874970247068895337375180395372917717958341139744690158938809568) (2029493706547897210031594595462304587009037095936337367821040152578078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405916164874970247068895337375180395372917717958341139744690158938809568 : Int) * 2029493706547897210031594595462304587009037095936337367821040152578078125 = (405916164874970247068895337375180395372917717958341139744690158938809568 : Int) * 2029493706547897210031594595462304587009037095936337367821040152578078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH3)) = q11EdgeS002G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 2 3 q11EdgeS002G007082P06LogH3 q11EdgeS002G007082P06LogH2 q11EdgeS002G007082P06LogH3_exact hBridge32
theorem q11EdgeS002G007082P06LogH1_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 1 5 = q11EdgeS002G007082P06LogH1 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH1 = N3.frac (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421) (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH2 = N3.frac (405916164874970247068895337375180395372917717958341139744690158938809568) (2029493706547897210031594595462304587009037095936337367821040152578078125) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2029493706547897210031594595462304587009037095936337367821040152578078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (405916164874970247068895337375180395372917717958341139744690158938809568 : Int) * (603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125 : Int) = (7259316574089221573678474617071431502168016728490166347093249746665470038329272758748254432 : Int) * 297599589562408259973025 * 2029493706547897210031594595462304587009037095936337367821040152578078125 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH2) = N3.frac (7259316574089221573678474617071431502168016728490166347093249746665470038329272758748254432) (603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125 + (7259316574089221573678474617071431502168016728490166347093249746665470038329272758748254432 : Int) * 3) * (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 : Int) = (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421 : Int) * 3 * 603976494088144842645457112442797244305460533193583061995323169106061823514489499309518842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH2)) = N3.frac (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421) (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421 : Int) * 1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 = (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421 : Int) * 1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH2)) = q11EdgeS002G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 1 4 q11EdgeS002G007082P06LogH2 q11EdgeS002G007082P06LogH1 q11EdgeS002G007082P06LogH2_exact hBridge32
theorem q11EdgeS002G007082P06LogH0_exact : hsum (q11EdgeS002G007082P06LogY ^ 2) 0 6 = q11EdgeS002G007082P06LogH0 := by
  have hBridge1 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt2 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge6 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge8 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P06LogH0 = N3.frac (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068) (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P06LogH1 = N3.frac (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421) (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375) := rfl
  have hInt19 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17883782914447929249 : Int) * (603998272037867110310178147866648458599967037243768532494364448855301819924604487127795087341421 : Int) * (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) = (3600591325942293426919645571798923836394881885943666720270308333472502103262933582990318680676941994926508705040943 : Int) * 297599589562408259973025 * 1811929482264434527936371337328391732916381599580749185985969507318185470543468497928556527734375 := rfl
  have hBridge23 : ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH1) = N3.frac (3600591325942293426919645571798923836394881885943666720270308333472502103262933582990318680676941994926508705040943) (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 + (3600591325942293426919645571798923836394881885943666720270308333472502103262933582990318680676941994926508705040943 : Int) * 1) * (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) = (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068 : Int) * 1 * 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH1)) = N3.frac (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068) (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068 : Int) * 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 = (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068 : Int) * 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P06LogY ^ 2) * q11EdgeS002G007082P06LogH1)) = q11EdgeS002G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 0 5 q11EdgeS002G007082P06LogH1 q11EdgeS002G007082P06LogH0 q11EdgeS002G007082P06LogH1_exact hBridge32
theorem q11EdgeS002G007082P06LogP0_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P06LogP0 := by
  have hBridge1 : q11EdgeS002G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P06LogP1_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P06LogP1 := by
  have hBridge1 : q11EdgeS002G007082P06LogP1 = N3.frac (17883782914447929249) (297599589562408259973025) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17883782914447929249 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 1 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP0 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17883782914447929249 : Int) * 297599589562408259973025 = (17883782914447929249 : Int) * 297599589562408259973025 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP0 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 0 q11EdgeS002G007082P06LogP0 q11EdgeS002G007082P06LogP1 q11EdgeS002G007082P06LogP0_exact hBridge19
theorem q11EdgeS002G007082P06LogP2_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P06LogP2 := by
  have hBridge1 : q11EdgeS002G007082P06LogP2 = N3.frac (319829691331099670296094743784109704001) (88565515707713855352657833059335674373727650625) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP1 = N3.frac (17883782914447929249) (297599589562408259973025) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88565515707713855352657833059335674373727650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17883782914447929249 : Int) * (17883782914447929249 : Int) * (88565515707713855352657833059335674373727650625 : Int) = (319829691331099670296094743784109704001 : Int) * 297599589562408259973025 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP1 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (319829691331099670296094743784109704001) (88565515707713855352657833059335674373727650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88565515707713855352657833059335674373727650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88565515707713855352657833059335674373727650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319829691331099670296094743784109704001 : Int) * 88565515707713855352657833059335674373727650625 = (319829691331099670296094743784109704001 : Int) * 88565515707713855352657833059335674373727650625 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP1 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 1 q11EdgeS002G007082P06LogP1 q11EdgeS002G007082P06LogP2 q11EdgeS002G007082P06LogP1_exact hBridge19
theorem q11EdgeS002G007082P06LogP3_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P06LogP3 := by
  have hBridge1 : q11EdgeS002G007082P06LogP3 = N3.frac (5719764769360275273918173785471346155330744916760780225249) (26357061123998665065345384356653306324792689557614771010662859124390625) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP2 = N3.frac (319829691331099670296094743784109704001) (88565515707713855352657833059335674373727650625) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (88565515707713855352657833059335674373727650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26357061123998665065345384356653306324792689557614771010662859124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319829691331099670296094743784109704001 : Int) * (17883782914447929249 : Int) * (26357061123998665065345384356653306324792689557614771010662859124390625 : Int) = (5719764769360275273918173785471346155330744916760780225249 : Int) * 88565515707713855352657833059335674373727650625 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP2 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (5719764769360275273918173785471346155330744916760780225249) (26357061123998665065345384356653306324792689557614771010662859124390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26357061123998665065345384356653306324792689557614771010662859124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26357061123998665065345384356653306324792689557614771010662859124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5719764769360275273918173785471346155330744916760780225249 : Int) * 26357061123998665065345384356653306324792689557614771010662859124390625 = (5719764769360275273918173785471346155330744916760780225249 : Int) * 26357061123998665065345384356653306324792689557614771010662859124390625 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP2 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 2 q11EdgeS002G007082P06LogP2 q11EdgeS002G007082P06LogP3 q11EdgeS002G007082P06LogP2_exact hBridge19
theorem q11EdgeS002G007082P06LogP4_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P06LogP4 := by
  have hBridge1 : q11EdgeS002G007082P06LogP4 = N3.frac (102291031456946491591630712492574598680461233155635131534792361394535835408001) (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP3 = N3.frac (5719764769360275273918173785471346155330744916760780225249) (26357061123998665065345384356653306324792689557614771010662859124390625) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (26357061123998665065345384356653306324792689557614771010662859124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5719764769360275273918173785471346155330744916760780225249 : Int) * (17883782914447929249 : Int) * (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 : Int) = (102291031456946491591630712492574598680461233155635131534792361394535835408001 : Int) * 26357061123998665065345384356653306324792689557614771010662859124390625 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP3 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (102291031456946491591630712492574598680461233155635131534792361394535835408001) (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102291031456946491591630712492574598680461233155635131534792361394535835408001 : Int) * 7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 = (102291031456946491591630712492574598680461233155635131534792361394535835408001 : Int) * 7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP3 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 3 q11EdgeS002G007082P06LogP3 q11EdgeS002G007082P06LogP4 q11EdgeS002G007082P06LogP3_exact hBridge19
theorem q11EdgeS002G007082P06LogP5_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P06LogP5 := by
  have hBridge1 : q11EdgeS002G007082P06LogP5 = N3.frac (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249) (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP4 = N3.frac (102291031456946491591630712492574598680461233155635131534792361394535835408001) (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102291031456946491591630712492574598680461233155635131534792361394535835408001 : Int) * (17883782914447929249 : Int) * (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 : Int) = (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249 : Int) * 7843850572573309644746196265490873302668318612903676129809391806572231474214149341682062890625 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP4 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249) (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249 : Int) * 2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 = (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249 : Int) * 2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP4 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 4 q11EdgeS002G007082P06LogP4 q11EdgeS002G007082P06LogP5 q11EdgeS002G007082P06LogP4_exact hBridge19
theorem q11EdgeS002G007082P06LogP6_exact : (q11EdgeS002G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P06LogP6 := by
  have hBridge1 : q11EdgeS002G007082P06LogP6 = N3.frac (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001) (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625) := rfl
  have hBridge2 : q11EdgeS002G007082P06LogP5 = N3.frac (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249) (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625) := rfl
  have hBridge3 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hInt4 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge8 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge10 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge9.trans hBridge8
  have hInt11 : (2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1829350600670995337838595419284175919484173405211533259301079773831708946040715532152807496521249 : Int) * (17883782914447929249 : Int) * (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 : Int) = (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001 : Int) * 2334326710986677974655574948471180133751355678293710233689677795162421099529931865816931139540779738160102916025390625 * 297599589562408259973025 := rfl
  have hBridge15 : (q11EdgeS002G007082P06LogP5 * (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001) (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001 : Int) * 694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 = (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001 : Int) * 694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 := rfl
  have hBridge19 : (q11EdgeS002G007082P06LogP5 * (q11EdgeS002G007082P06LogY ^ 2)) = q11EdgeS002G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06LogY ^ 2) 5 q11EdgeS002G007082P06LogP5 q11EdgeS002G007082P06LogP6 q11EdgeS002G007082P06LogP5_exact hBridge19
def q11EdgeS002G007082P06LogPositive : QI := ⟨((745076224185 : Rat) / 1099511627776), ((745076224187 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P06LogPositive_exact : logPos q11EdgeS002G007082P06LogArgument q11EdgeS002G007082P06LogK = q11EdgeS002G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P06LogArgument q11EdgeS002G007082P06LogK q11EdgeS002G007082P06LogDown q11EdgeS002G007082P06LogUp q11EdgeS002G007082P06LogY q11EdgeS002G007082P06LogH0 q11EdgeS002G007082P06LogP6 q11EdgeS002G007082P06LogPositive
    q11EdgeS002G007082P06LogDown_exact q11EdgeS002G007082P06LogUp_exact q11EdgeS002G007082P06LogY_exact q11EdgeS002G007082P06LogH0_exact q11EdgeS002G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06LogDown = N3.frac (270648984751) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082P06LogUp = N3.frac (1082595939005) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P06LogY = N3.frac (-4228922193) (545526891695) := rfl
  have hBridge7 : q11EdgeS002G007082P06LogH0 = N3.frac (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068) (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125) := rfl
  have hBridge8 : q11EdgeS002G007082P06LogP6 = N3.frac (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001) (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270648984751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270648984750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545526891695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545526891694 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4228922193 : Int) * 1 < (0 : Int) * 545526891695 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4228922192 rfl
  have hBridge16 : q11EdgeS002G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P06LogY) = N3.frac (4228922193) (545526891695) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4228922193) (545526891695))
  have hInt18 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4228922193 : Int) * (179746757337300146341906190677852669222690782110501631660825460535839897165908016601486688063320716780322851042660119068 : Int) * (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) = (-760135051223494175567434855681660866460125107643627728493176238759459013019746214402639491945045168468974810479338567282687676124 : Int) * 545526891695 * 179743156745974204048479271032280870298854387228615687994105190227506424663804753667903697744640039838327924533955078125 := rfl
  have hBridge22 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0) = N3.frac (-760135051223494175567434855681660866460125107643627728493176238759459013019746214402639491945045168468974810479338567282687676124) (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-760135051223494175567434855681660866460125107643627728493176238759459013019746214402639491945045168468974810479338567282687676124 : Int) * (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) = (-1520270102446988351134869711363321732920250215287255456986352477518918026039492428805278983890090336937949620958677134565375352248 : Int) * 1 * 98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) = N3.frac (-1520270102446988351134869711363321732920250215287255456986352477518918026039492428805278983890090336937949620958677134565375352248) (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378974624599100258016840064895942821892178451877803626185903183702974927796440641857307462796811402190319944310395231872843835204690248126862327880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4228922193 : Int) * (32715709016815002998927788286913554748816101074733647319213556819979755688605423622835395575157669719297919177112001 : Int) * (378974624599100258016840064895942821892178451877803626185903183702974927796440641857307462796811402190319944310395231872843835204690248126862327880859375 : Int) = (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 545526891695 * 694694671094201773467423501101219753852300422987681522393484587434394942649190425914531345781471507464509658099624312550350406066777587890625 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) = N3.frac (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193) (378974624599100258016840064895942821892178451877803626185903183702974927796440641857307462796811402190319944310395231872843835204690248126862327880859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545526891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4228922193 : Int) * (-4228922193 : Int) * (297599589562408259973025 : Int) = (17883782914447929249 : Int) * 545526891695 * 545526891695 := rfl
  have hBridge37 : (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) = N3.frac (17883782914447929249) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P06LogY ^ 2) = (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogY) := pow_two q11EdgeS002G007082P06LogY
  have hBridge39 : (q11EdgeS002G007082P06LogY ^ 2) = N3.frac (17883782914447929249) (297599589562408259973025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297599589562408259973025 - (17883782914447929249 : Int) * 1) * (297599589562408259973025 : Int) = (297581705779493812043776 : Int) * 1 * 297599589562408259973025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2)) = N3.frac (297581705779493812043776) (297599589562408259973025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (378974624599100258016840064895942821892178451877803626185903183702974927796440641857307462796811402190319944310395231872843835204690248126862327880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297599589562408259973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (378951850710445437045222714946682150944947089881212788082200220908980049696511045745889989829362766775736737518486536031268228707324774894796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297581705779493812043776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 297599589562408259973025 * (378951850710445437045222714946682150944947089881212788082200220908980049696511045745889989829362766775736737518486536031268228707324774894796800000000000 : Int) = (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 378974624599100258016840064895942821892178451877803626185903183702974927796440641857307462796811402190319944310395231872843835204690248126862327880859375 * (297581705779493812043776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))) = N3.frac (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193) (378951850710445437045222714946682150944947089881212788082200220908980049696511045745889989829362766775736737518486536031268228707324774894796800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (378951850710445437045222714946682150944947089881212788082200220908980049696511045745889989829362766775736737518486536031268228707324774894796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * (189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 : Int) = (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 1 * 378951850710445437045222714946682150944947089881212788082200220908980049696511045745889989829362766775736737518486536031268228707324774894796800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2)))) = N3.frac (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193) (189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1082595939005 : Int) * 274877906944 - (270648984751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082595939004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270648984751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1082595939004 : Int) = (1 : Int) * 1099511627776 * (270648984751 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) / q11EdgeS002G007082P06LogDown) = N3.frac (1) (1082595939004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1520270102446988351134869711363321732920250215287255456986352477518918026039492428805278983890090336937949620958677134565375352248 : Int) * 189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 - (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875) * (2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000 : Int) = (-45240457033174060313843805671702557506381127821209202815281744166706096334949683224417692875090073141763939550324638213592226630949369078599291682889017 : Int) * 98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 * 189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) = N3.frac (-45240457033174060313843805671702557506381127821209202815281744166706096334949683224417692875090073141763939550324638213592226630949369078599291682889017) (2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45240457033174060313843805671702557506381127821209202815281744166706096334949683224417692875090073141763939550324638213592226630949369078599291682889017 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000) * (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Int) = (96548533984560491756949028297384201382631427580491386916155653947711072617836552123554711906447707889541189338748336291862228172460357877577633480555550051510219 : Int) * 2917929250470429865248214905089452562276092592085338468232941700999146382663135052243352921686093304173172878892346327440765361046400766689935360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogK : Rat) * L2.lo)) = N3.frac (96548533984560491756949028297384201382631427580491386916155653947711072617836552123554711906447707889541189338748336291862228172460357877577633480555550051510219) (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1520270102446988351134869711363321732920250215287255456986352477518918026039492428805278983890090336937949620958677134565375352248 : Int) * 189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 + (138352187920939176357527279090934183149788950310672272712057165742478894642261473178775065933718268950103050786809238675538193 : Int) * 98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875) * (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) = (-226202285165870301569219007052275847707272480046845034072544515766032133831218418465284940033700590800552828220263037275347714838877024224373702381563363 : Int) * 98054725603078478239218581817879637180343479584240621629138133907678269737488092640816654517230262779644002997129045254292138671875 * 189475925355222718522611357473341075472473544940606394041100110454490024848255522872944994914681383387868368759243268015634114353662387447398400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) = N3.frac (-226202285165870301569219007052275847707272480046845034072544515766032133831218418465284940033700590800552828220263037275347714838877024224373702381563363) (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082595939004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-226202285165870301569219007052275847707272480046845034072544515766032133831218418465284940033700590800552828220263037275347714838877024224373702381563363 : Int) * 1082595939004 + (1 : Int) * 14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000) * (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) = (-226202285152393762699347776941591320555167095414719565308987487065492661005620119207288848415085365012276519511781211758701467438592584569154502381563363 : Int) * 14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 * 1082595939004 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) / q11EdgeS002G007082P06LogDown)) = N3.frac (-226202285152393762699347776941591320555167095414719565308987487065492661005620119207288848415085365012276519511781211758701467438592584569154502381563363) (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-226202285152393762699347776941591320555167095414719565308987487065492661005620119207288848415085365012276519511781211758701467438592584569154502381563363 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000) * (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Int) = (96548533984692098581992591751185701541840212914639567693292389267324983877702694754607400850526620740691188780625996895672047802446842178955033703584004405352501 : Int) * 14589646252352149326241074525447262811380462960426692341164708504995731913315675261216764608430466520865864394461731637203826805232003833449676800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) / q11EdgeS002G007082P06LogDown)) + ((q11EdgeS002G007082P06LogK : Rat) * L2.hi)) = N3.frac (96548533984692098581992591751185701541840212914639567693292389267324983877702694754607400850526620740691188780625996895672047802446842178955033703584004405352501) (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745076224185 : Int) * 142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 ≤ (96548533984560491756949028297384201382631427580491386916155653947711072617836552123554711906447707889541189338748336291862228172460357877577633480555550051510219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34007881854560691649665687673464600624818296735025868311919816874953453902589829269141140000546165550707789835638585125252620313423541181629281927041539788242944 rfl
  have hInt115 : (96548533984560491756949028297384201382631427580491386916155653947711072617836552123554711906447707889541189338748336291862228172460357877577633480555550051510219 : Int) * 1099511627776 < ((745076224185 : Int)+1) * 142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108469132328565766614407305739106325267569036862891049082266789619145490563383561953678826878657609067122917141526762894316000831420246254402718072958460211757055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogK : Rat) * L2.lo))) = N3.frac (745076224185) 1099511627776 := root129_rdn_cert (745076224185 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745076224187 : Int)-1) * 142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 < (96548533984692098581992591751185701541840212914639567693292389267324983877702694754607400850526620740691188780625996895672047802446842178955033703584004405352501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36234102101513928586424709503268393721453287795833486712896399570291933575545863372325279085723470813275195204275045605081374255515231866638568885483301582667775 rfl
  have hInt119 : (96548533984692098581992591751185701541840212914639567693292389267324983877702694754607400850526620740691188780625996895672047802446842178955033703584004405352501 : Int) * 1099511627776 ≤ (745076224187 : Int) * 142477014183126458264072993412570925892387333597916917394186606494098944465973391222819966879203774617830706977165348019568621144843787436032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106242912081612529677648283909302532170934045802083430681290206923807010890427527850494687793480303804555511772890302414487246889328555569393431114516698417332224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) / q11EdgeS002G007082P06LogDown)) + ((q11EdgeS002G007082P06LogK : Rat) * L2.hi))) = N3.frac (745076224187) 1099511627776 := root129_rup_cert (745076224187 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P06LogPositive.lo = N3.frac (745076224185) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G007082P06LogPositive.hi = N3.frac (745076224187) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745076224185 : Int) * 1099511627776 = (745076224185 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogK : Rat) * L2.lo))) = q11EdgeS002G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745076224187 : Int) * 1099511627776 = (745076224187 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P06LogY * q11EdgeS002G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P06LogY) * q11EdgeS002G007082P06LogP6) / ((1 : Rat) - (q11EdgeS002G007082P06LogY ^ 2))))) + ((q11EdgeS002G007082P06LogUp - q11EdgeS002G007082P06LogDown) / q11EdgeS002G007082P06LogDown)) + ((q11EdgeS002G007082P06LogK : Rat) * L2.hi))) = q11EdgeS002G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P06LogValue : QI := ⟨((745076224185 : Rat) / 1099511627776), ((745076224187 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P06LogValue_exact : logI q11EdgeS002G007082P06LogArgument = q11EdgeS002G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P06LogArgument q11EdgeS002G007082P06LogK q11EdgeS002G007082P06LogPositive q11EdgeS002G007082P06LogValue q11EdgeS002G007082P06LogK_exact q11EdgeS002G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06LogArgument = N3.frac (3104785716952294546527320510211979503988801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (3104785716952294546527320510211979503988801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3104785716952294546527320510211979503988800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P06LogPositive.lo = N3.frac (745076224185) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082P06LogPositive.hi = N3.frac (745076224187) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P06LogValue.lo = N3.frac (745076224185) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082P06LogValue.hi = N3.frac (745076224187) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745076224185 : Int) * 1099511627776 = (745076224185 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082P06LogPositive.lo = q11EdgeS002G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745076224187 : Int) * 1099511627776 = (745076224187 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P06LogPositive.hi = q11EdgeS002G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P06AtanMagnitude : Rat := ((1751504916454922466849 : Rat) / 192396061775000000000)
def q11EdgeS002G007082P06AtanReduced : Rat := ((192396061775000000000 : Rat) / 1751504916454922466849)
def q11EdgeS002G007082P06AtanRatio : Rat := ((192396061775000000000 : Rat) / 1751504916454922466849)
def q11EdgeS002G007082P06AtanDown : Rat := ((120777112911 : Rat) / 1099511627776)
def q11EdgeS002G007082P06AtanUp : Rat := ((7548569557 : Rat) / 68719476736)
def q11EdgeS002G007082P06AtanIndex : Nat := 0
theorem q11EdgeS002G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P06AtanArgument = q11EdgeS002G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P06AtanArgument = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (1751504916454922466849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751504916454922466849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P06AtanMagnitude = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1751504916454922466849 : Int) * 192396061775000000000 = (1751504916454922466849 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082P06AtanArgument = q11EdgeS002G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P06AtanMagnitude = q11EdgeS002G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P06AtanMagnitude = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (1751504916454922466849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559108854679922466848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (1751504916454922466849 : Int) = (192396061775000000000 : Int) * 1 * (1751504916454922466849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P06AtanMagnitude) = N3.frac (192396061775000000000) (1751504916454922466849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P06AtanReduced = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hInt14 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 1751504916454922466849 = (192396061775000000000 : Int) * 1751504916454922466849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P06AtanMagnitude) = q11EdgeS002G007082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P06AtanIndex_exact : atIdx q11EdgeS002G007082P06AtanReduced = q11EdgeS002G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P06AtanReduced = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1751504916454922466849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751504916454922466848 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 1751504916454922466849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212336422254922466848 rfl
  have hBridge13 : q11EdgeS002G007082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P06AtanIndex]
theorem q11EdgeS002G007082P06AtanRatio_exact : (q11EdgeS002G007082P06AtanReduced - (q11EdgeS002G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P06AtanReduced * ((q11EdgeS002G007082P06AtanIndex : Rat) / 4)) = q11EdgeS002G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P06AtanReduced = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 1751504916454922466849) * (1751504916454922466849 : Int) = (192396061775000000000 : Int) * 1751504916454922466849 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P06AtanReduced - ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (1751504916454922466849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1751504916454922466849 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P06AtanReduced * ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P06AtanReduced * ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (1751504916454922466849 : Int) = (192396061775000000000 : Int) * 1751504916454922466849 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P06AtanReduced - ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P06AtanReduced * ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (1751504916454922466849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P06AtanRatio = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hInt35 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1751504916454922466849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 1751504916454922466849 = (192396061775000000000 : Int) * 1751504916454922466849 := rfl
  have hBridge38 : ((q11EdgeS002G007082P06AtanReduced - ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P06AtanReduced * ((q11EdgeS002G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P06AtanDown_exact : rdn q11EdgeS002G007082P06AtanRatio = q11EdgeS002G007082P06AtanDown := by
  have hBridge1 : q11EdgeS002G007082P06AtanRatio = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hInt2 : 0 < (1751504916454922466849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120777112911 : Int) * 1751504916454922466849 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1074309242027672612561 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((120777112911 : Int)+1) * 1751504916454922466849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677195674427249854287 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P06AtanRatio) = N3.frac (120777112911) 1099511627776 := root129_rdn_cert (120777112911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120777112911 : Int) * 1099511627776 = (120777112911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P06AtanRatio) = q11EdgeS002G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P06AtanUp_exact : rup q11EdgeS002G007082P06AtanRatio = q11EdgeS002G007082P06AtanUp := by
  have hBridge1 : q11EdgeS002G007082P06AtanRatio = N3.frac (192396061775000000000) (1751504916454922466849) := rfl
  have hInt2 : 0 < (1751504916454922466849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120777112912 : Int)-1) * 1751504916454922466849 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074309242027672612560 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (120777112912 : Int) * 1751504916454922466849 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677195674427249854288 rfl
  have hBridge5 : (rup q11EdgeS002G007082P06AtanRatio) = N3.frac (120777112912) 1099511627776 := root129_rup_cert (120777112912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P06AtanUp = N3.frac (7548569557) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120777112912 : Int) * 68719476736 = (7548569557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P06AtanRatio) = q11EdgeS002G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P06AtanH0 : Rat := ((141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G007082P06AtanH1 : Rat := ((116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G007082P06AtanH2 : Rat := ((19269367105176421996669827376074670367103374586156038694491603981850066011 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G007082P06AtanH3 : Rat := ((15927132541220251303798223934989376543409403716935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G007082P06AtanH4 : Rat := ((13166900016732872935722647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P06AtanP1 : Rat := ((14587111003116442893921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082P06AtanP2 : Rat := ((212783807417240796847285920773070697258754241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082P06AtanP3 : Rat := ((3103901018461043401906724428689647859789391408478348348573371868961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082P06AtanP4 : Rat := ((45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082P06AtanP5 : Rat := ((660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082P06AtanP6 : Rat := ((9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082P06AtanH6_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 6 0 = q11EdgeS002G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P06AtanH5_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 5 1 = q11EdgeS002G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14587111003116442893921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH6)) = q11EdgeS002G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 5 0 q11EdgeS002G007082P06AtanH6 q11EdgeS002G007082P06AtanH5 q11EdgeS002G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e61becf70fd8f4df : q11EdgeS002G007082P06AtanH4 = N3.frac (13166900016732872935722647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanH4_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 4 2 = q11EdgeS002G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH4 = N3.frac (13166900016732872935722647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61becf70fd8f4df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14587111003116442893921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14587111003116442893921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH5) = N3.frac (-14587111003116442893921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14587111003116442893921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166900016732872935722647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH5)) = N3.frac (13166900016732872935722647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166900016732872935722647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166900016732872935722647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH5)) = q11EdgeS002G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 4 1 q11EdgeS002G007082P06AtanH5 q11EdgeS002G007082P06AtanH4 q11EdgeS002G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b65580f6653f2d2 : q11EdgeS002G007082P06AtanH3 = N3.frac (15927132541220251303798223934989376543409403716935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanH3_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 3 3 = q11EdgeS002G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH3 = N3.frac (15927132541220251303798223934989376543409403716935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b65580f6653f2d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH4 = N3.frac (13166900016732872935722647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61becf70fd8f4df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14587111003116442893921 : Int) * (13166900016732872935722647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21340781345668685206044174984248096115122036543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH4) = N3.frac (-21340781345668685206044174984248096115122036543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21340781345668685206044174984248096115122036543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15927132541220251303798223934989376543409403716935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH4)) = N3.frac (15927132541220251303798223934989376543409403716935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15927132541220251303798223934989376543409403716935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15927132541220251303798223934989376543409403716935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH4)) = q11EdgeS002G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 3 2 q11EdgeS002G007082P06AtanH4 q11EdgeS002G007082P06AtanH3 q11EdgeS002G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_24d8f46bc55d847d : q11EdgeS002G007082P06AtanH2 = N3.frac (19269367105176421996669827376074670367103374586156038694491603981850066011) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanH2_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 2 4 = q11EdgeS002G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH2 = N3.frac (19269367105176421996669827376074670367103374586156038694491603981850066011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24d8f46bc55d847d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH3 = N3.frac (15927132541220251303798223934989376543409403716935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b65580f6653f2d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14587111003116442893921 : Int) * (15927132541220251303798223934989376543409403716935 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-33190121477161125749289026419486661399789655895153968969212846473750305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH3) = N3.frac (-33190121477161125749289026419486661399789655895153968969212846473750305) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-33190121477161125749289026419486661399789655895153968969212846473750305 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19269367105176421996669827376074670367103374586156038694491603981850066011 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH3)) = N3.frac (19269367105176421996669827376074670367103374586156038694491603981850066011) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19269367105176421996669827376074670367103374586156038694491603981850066011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19269367105176421996669827376074670367103374586156038694491603981850066011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH3)) = q11EdgeS002G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 2 3 q11EdgeS002G007082P06AtanH3 q11EdgeS002G007082P06AtanH2 q11EdgeS002G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b18ba1229e9f3785 : q11EdgeS002G007082P06AtanH1 = N3.frac (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanH1_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 1 5 = q11EdgeS002G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH1 = N3.frac (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b18ba1229e9f3785
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH2 = N3.frac (19269367105176421996669827376074670367103374586156038694491603981850066011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24d8f46bc55d847d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14587111003116442893921 : Int) * (19269367105176421996669827376074670367103374586156038694491603981850066011 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-281084396923009024433546533232197998785985329279078983890289126823619967374818127478845720619131 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH2) = N3.frac (-281084396923009024433546533232197998785985329279078983890289126823619967374818127478845720619131) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-281084396923009024433546533232197998785985329279078983890289126823619967374818127478845720619131 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH2)) = N3.frac (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH2)) = q11EdgeS002G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 1 4 q11EdgeS002G007082P06AtanH2 q11EdgeS002G007082P06AtanH1 q11EdgeS002G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1b74483f0784667 : q11EdgeS002G007082P06AtanH0 = N3.frac (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanH0_exact : hsum (-q11EdgeS002G007082P06AtanDown ^ 2) 0 6 = q11EdgeS002G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge8 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (-14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P06AtanH0 = N3.frac (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1b74483f0784667
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P06AtanH1 = N3.frac (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b18ba1229e9f3785
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14587111003116442893921 : Int) * (116636033784881027458425554239628772306790792741778665395416421049751225015810775868826377619654287 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-567127590594433069331374533639736366067256796456943736842434883713735444225593290333359997798198151817917317875277963109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH1) = N3.frac (-567127590594433069331374533639736366067256796456943736842434883713735444225593290333359997798198151817917317875277963109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-567127590594433069331374533639736366067256796456943736842434883713735444225593290333359997798198151817917317875277963109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH1)) = N3.frac (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P06AtanDown ^ 2)) * q11EdgeS002G007082P06AtanH1)) = q11EdgeS002G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P06AtanDown ^ 2) 0 5 q11EdgeS002G007082P06AtanH1 q11EdgeS002G007082P06AtanH0 q11EdgeS002G007082P06AtanH1_exact hBridge33
theorem q11EdgeS002G007082P06AtanP0_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c5a59cae3fc2d6d : q11EdgeS002G007082P06AtanP1 = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP1_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP1 = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c5a59cae3fc2d6d
  have hBridge2 : q11EdgeS002G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP0 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14587111003116442893921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14587111003116442893921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP0 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 0 q11EdgeS002G007082P06AtanP0 q11EdgeS002G007082P06AtanP1 q11EdgeS002G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfe55fb9e256bfdc : q11EdgeS002G007082P06AtanP2 = N3.frac (212783807417240796847285920773070697258754241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP2_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP2 = N3.frac (212783807417240796847285920773070697258754241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe55fb9e256bfdc
  have hBridge2 : q11EdgeS002G007082P06AtanP1 = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c5a59cae3fc2d6d
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14587111003116442893921 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (212783807417240796847285920773070697258754241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP1 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (212783807417240796847285920773070697258754241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212783807417240796847285920773070697258754241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (212783807417240796847285920773070697258754241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP1 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 1 q11EdgeS002G007082P06AtanP1 q11EdgeS002G007082P06AtanP2 q11EdgeS002G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ebe41a824f7d8350 : q11EdgeS002G007082P06AtanP3 = N3.frac (3103901018461043401906724428689647859789391408478348348573371868961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP3_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP3 = N3.frac (3103901018461043401906724428689647859789391408478348348573371868961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebe41a824f7d8350
  have hBridge2 : q11EdgeS002G007082P06AtanP2 = N3.frac (212783807417240796847285920773070697258754241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe55fb9e256bfdc
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212783807417240796847285920773070697258754241 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3103901018461043401906724428689647859789391408478348348573371868961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP2 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (3103901018461043401906724428689647859789391408478348348573371868961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3103901018461043401906724428689647859789391408478348348573371868961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3103901018461043401906724428689647859789391408478348348573371868961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP2 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 2 q11EdgeS002G007082P06AtanP2 q11EdgeS002G007082P06AtanP3 q11EdgeS002G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5837163b6ace71e4 : q11EdgeS002G007082P06AtanP4 = N3.frac (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP4_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP4 = N3.frac (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5837163b6ace71e4
  have hBridge2 : q11EdgeS002G007082P06AtanP3 = N3.frac (3103901018461043401906724428689647859789391408478348348573371868961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebe41a824f7d8350
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3103901018461043401906724428689647859789391408478348348573371868961 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP3 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP3 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 3 q11EdgeS002G007082P06AtanP3 q11EdgeS002G007082P06AtanP4 q11EdgeS002G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e14ca32549606530 : q11EdgeS002G007082P06AtanP5 = N3.frac (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP5_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP5 = N3.frac (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14ca32549606530
  have hBridge2 : q11EdgeS002G007082P06AtanP4 = N3.frac (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5837163b6ace71e4
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45276948698977419551848074232946852849515720672056483467920105239309891950105711235486081 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP4 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP4 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 4 q11EdgeS002G007082P06AtanP4 q11EdgeS002G007082P06AtanP5 q11EdgeS002G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fcd318faaf61c5f1 : q11EdgeS002G007082P06AtanP6 = N3.frac (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanP6_exact : (q11EdgeS002G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P06AtanP6 = N3.frac (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fcd318faaf61c5f1
  have hBridge2 : q11EdgeS002G007082P06AtanP5 = N3.frac (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14ca32549606530
  have hBridge3 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120777112911 : Int) * (120777112911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14587111003116442893921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P06AtanDown ^ 2) = (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanDown) := pow_two q11EdgeS002G007082P06AtanDown
  have hBridge10 : (q11EdgeS002G007082P06AtanDown ^ 2) = N3.frac (14587111003116442893921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (660459876554392230527731959253829978982807836066416640270823104594630584013012265443891867366579206580755013601 : Int) * (14587111003116442893921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P06AtanP5 * (q11EdgeS002G007082P06AtanDown ^ 2)) = N3.frac (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P06AtanP5 * (q11EdgeS002G007082P06AtanDown ^ 2)) = q11EdgeS002G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P06AtanDown ^ 2) 5 q11EdgeS002G007082P06AtanP5 q11EdgeS002G007082P06AtanP6 q11EdgeS002G007082P06AtanP5_exact hBridge19
def q11EdgeS002G007082P06AtanSeries : QI := ⟨((20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Rat) / (55 * 2 ^ 520)), ((20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G007082P06AtanShifted : QI := ⟨((20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Rat) / (55 * 2 ^ 520)), ((20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G007082P06AtanPositive : QI := ⟨((5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Rat) / (1049041748046875 * 2 ^ 520)), ((5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS002G007082P06AtanValue : QI := ⟨((1606813999055 : Rat) / 1099511627776), ((1606813999057 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fdca1d4ca0f0332 : q11EdgeS002G007082P06AtanSeries.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e82c49e17690616 : q11EdgeS002G007082P06AtanSeries.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanSeries_exact : atser q11EdgeS002G007082P06AtanRatio = q11EdgeS002G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P06AtanRatio q11EdgeS002G007082P06AtanDown q11EdgeS002G007082P06AtanUp q11EdgeS002G007082P06AtanH0 q11EdgeS002G007082P06AtanP6 q11EdgeS002G007082P06AtanSeries
    q11EdgeS002G007082P06AtanDown_exact q11EdgeS002G007082P06AtanUp_exact q11EdgeS002G007082P06AtanH0_exact q11EdgeS002G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06AtanDown = N3.frac (120777112911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P06AtanUp = N3.frac (7548569557) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G007082P06AtanH0 = N3.frac (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1b74483f0784667
  have hBridge7 : q11EdgeS002G007082P06AtanP6 = N3.frac (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fcd318faaf61c5f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120777112911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120777112911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (120777112911 : Int) * (141456615704185539361744179926525916722066561809150349468843829726021883766700672414297134432609382577156757140625834172571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (17084721646912352662786811692883120327908816140881312190773660099445403250547725094121187976071009319879257826519971879064169926164181 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) = N3.frac (17084721646912352662786811692883120327908816140881312190773660099445403250547725094121187976071009319879257826519971879064169926164181) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120777112911 : Int) * (9634201532403502493253491208952258226691490151874711164414625919652600318256195569230961203313999173474302651119088952971830155219521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1163591046286427045839546923488572785853546740035816528630017559917709322532783066890305718689715305561666527451196846980531499659262743808335631 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) = N3.frac (1163591046286427045839546923488572785853546740035816528630017559917709322532783066890305718689715305561666527451196846980531499659262743808335631) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1163591046286427045839546923488572785853546740035816528630017559917709322532783066890305718689715305561666527451196846980531499659262743808335631 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (89507003560494388141503609499120983527195903079678194510001350762900717117906389760792747591516561966282040573168988229271653819943287985256587 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat)) = N3.frac (89507003560494388141503609499120983527195903079678194510001350762900717117906389760792747591516561966282040573168988229271653819943287985256587) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((17084721646912352662786811692883120327908816140881312190773660099445403250547725094121187976071009319879257826519971879064169926164181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (89507003560494388141503609499120983527195903079678194510001350762900717117906389760792747591516561966282040573168988229271653819943287985256587 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) - ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat))) = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((17084721646912352662786811692883120327908816140881312190773660099445403250547725094121187976071009319879257826519971879064169926164181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (89507003560494388141503609499120983527195903079678194510001350762900717117906389760792747591516561966282040573168988229271653819943287985256587 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20654161119886236015198683700820621575101599224247990689364198271002052290256296549805814518699009283006578423759573531108205261328818301233286699034599794141 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) + ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat))) = N3.frac (20654161119886236015198683700820621575101599224247990689364198271002052290256296549805814518699009283006578423759573531108205261328818301233286699034599794141) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7548569557 : Int) * 1099511627776 - (120777112911 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082P06AtanUp - q11EdgeS002G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((20654161119886236015198683700820621575101599224247990689364198271002052290256296549805814518699009283006578423759573531108205261328818301233286699034599794141 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) + ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P06AtanUp - q11EdgeS002G007082P06AtanDown)) = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P06AtanSeries.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fdca1d4ca0f0332
  have hBridge52 : q11EdgeS002G007082P06AtanSeries.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e82c49e17690616
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) - ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat))) = q11EdgeS002G007082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanH0) + ((q11EdgeS002G007082P06AtanDown * q11EdgeS002G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P06AtanUp - q11EdgeS002G007082P06AtanDown)) = q11EdgeS002G007082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8cb7766b3ac2b9a : q11EdgeS002G007082P06AtanShifted.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e050309484ad587 : q11EdgeS002G007082P06AtanShifted.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanShifted_exact : atanS q11EdgeS002G007082P06AtanReduced = q11EdgeS002G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P06AtanReduced q11EdgeS002G007082P06AtanRatio q11EdgeS002G007082P06AtanIndex q11EdgeS002G007082P06AtanSeries q11EdgeS002G007082P06AtanShifted
    q11EdgeS002G007082P06AtanIndex_exact q11EdgeS002G007082P06AtanRatio_exact q11EdgeS002G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06AtanSeries.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fdca1d4ca0f0332
  have hBridge5 : q11EdgeS002G007082P06AtanSeries.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e82c49e17690616
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P06AtanSeries.lo) = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P06AtanSeries.hi) = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P06AtanShifted.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cb7766b3ac2b9a
  have hBridge17 : q11EdgeS002G007082P06AtanShifted.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e050309484ad587
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P06AtanSeries.lo) = q11EdgeS002G007082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P06AtanSeries.hi) = q11EdgeS002G007082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5c06a634d9e02c4 : q11EdgeS002G007082P06AtanPositive.lo = N3.frac (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7204e11e1886468b : q11EdgeS002G007082P06AtanPositive.hi = N3.frac (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P06AtanPositive_exact : atanP q11EdgeS002G007082P06AtanMagnitude = q11EdgeS002G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P06AtanMagnitude q11EdgeS002G007082P06AtanReduced q11EdgeS002G007082P06AtanShifted q11EdgeS002G007082P06AtanPositive
    q11EdgeS002G007082P06AtanReduced_exact q11EdgeS002G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06AtanMagnitude = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (1751504916454922466849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559108854679922466848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P06AtanShifted.lo = N3.frac (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cb7766b3ac2b9a
  have hBridge24 : q11EdgeS002G007082P06AtanShifted.hi = N3.frac (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e050309484ad587
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20654161120057932185466063273546609422740223371064163587210771684299305923035691995440901627805626118675070482173364012319882625588067939895647554726445753821 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P06AtanShifted.hi) = N3.frac (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20654161119876390244807029318125056178056695916059999140025433669605952141672377470922844815825322080771511601943282506645156672623598419313092937356221569571 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P06AtanShifted.lo) = N3.frac (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P06AtanPositive.lo = N3.frac (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5c06a634d9e02c4
  have hBridge46 : q11EdgeS002G007082P06AtanPositive.hi = N3.frac (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7204e11e1886468b
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P06AtanShifted.hi) = q11EdgeS002G007082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P06AtanShifted.lo) = q11EdgeS002G007082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P06AtanValue_exact : atanI q11EdgeS002G007082P06AtanArgument = q11EdgeS002G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P06AtanArgument q11EdgeS002G007082P06AtanMagnitude q11EdgeS002G007082P06AtanPositive q11EdgeS002G007082P06AtanValue
    q11EdgeS002G007082P06AtanMagnitude_exact q11EdgeS002G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06AtanArgument = N3.frac (1751504916454922466849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (1751504916454922466849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751504916454922466849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P06AtanPositive.lo = N3.frac (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5c06a634d9e02c4
  have hBridge10 : q11EdgeS002G007082P06AtanPositive.hi = N3.frac (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7204e11e1886468b
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1606813999055 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1639698802478830732964414495918294362017347925014419705681693015676917285023657225410939832653827973080327039334479642502629164060836333012913817411383408449466115689545728 rfl
  have hInt13 : (5262066077610674797042656869347801893336912685718310202334518581671930913953060235303921110760586614073823308655345551979917804031987190804614417590594783413193937493314903 : Int) * 1099511627776 < ((1606813999055 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1961030866206925324050094170592064705420958325632951562749927489228829891021484784960657268904666599785648313205836435607509818139637599345747562936930191550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P06AtanPositive.lo) = N3.frac (1606813999055) 1099511627776 := root129_rdn_cert (1606813999055 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1606813999057 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1846179592958039148742182215719794421566296640829975639680468389350872445691519363575075097474355546994230356141444388293413960689934580570431240177267275245272836652138495 rfl
  have hInt17 : (5262066077614137434783801881892233810155408222806282004370038856186378284008355287835279238348810676899415556252487418797088980861912692409889741281394214694745850352087721 : Int) * 1099511627776 ≤ (1606813999057 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1754550075727716908272326450790564645872009609817395628751152115554874730353622646796522004084139025871744996398871689816725021510539351788230140171046324754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS002G007082P06AtanPositive.hi) = N3.frac (1606813999057) 1099511627776 := root129_rup_cert (1606813999057 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P06AtanValue.lo = N3.frac (1606813999055) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P06AtanValue.hi = N3.frac (1606813999057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606813999055 : Int) * 1099511627776 = (1606813999055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P06AtanPositive.lo) = q11EdgeS002G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606813999057 : Int) * 1099511627776 = (1606813999057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P06AtanPositive.hi) = q11EdgeS002G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P06 : EV := ⟨⟨((-767853596927 : Rat) / 1099511627776), ((-191963399231 : Rat) / 274877906944)⟩, ⟨((745076224185 : Rat) / 2199023255552), ((745076224187 : Rat) / 2199023255552)⟩, ⟨((1606813999055 : Rat) / 1099511627776), ((1606813999057 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P06AtU_exact : edge q11EdgeS002G007082P06U q11EdgeS002G007082Y = q11EdgeS002G007082P06 := by
  refine q11Edge082_exact q11EdgeS002G007082P06U q11EdgeS002G007082Y q11EdgeS002G007082P06LogArgument q11EdgeS002G007082P06AtanArgument q11EdgeS002G007082P06LogValue q11EdgeS002G007082P06AtanValue q11EdgeS002G007082P06
    q11EdgeS002G007082P06LogArgument_exact q11EdgeS002G007082P06AtanArgument_exact q11EdgeS002G007082P06LogValue_exact q11EdgeS002G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P06U = N3.frac (1751504916454922466849) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (1751504916454922466849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751504916454922466849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P06LogValue.lo = N3.frac (745076224185) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082P06LogValue.hi = N3.frac (745076224187) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (745076224185 : Int) * (2199023255552 : Int) = (745076224185 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) = N3.frac (745076224185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745076224187 : Int) * (2199023255552 : Int) = (745076224187 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) = N3.frac (745076224187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P06AtanValue.lo = N3.frac (1606813999055) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P06AtanValue.hi = N3.frac (1606813999057) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((745076224185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453947031367 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1453947031367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1751504916454922466849 : Int) * (-1453947031367 : Int) * (2761196770502753105802438901760000 : Int) = (-2546595373704339870349256020652583 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2546595373704339870349256020652583) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1606813999055 : Int) * (4314369953910551727816310784 : Int) = (966077141947251786320703125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.lo) = N3.frac (966077141947251786320703125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2546595373704339870349256020652583 : Int) * 4314369953910551727816310784 + (966077141947251786320703125 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (-1928306002858098727104006020652583 : Int) * 2761196770502753105802438901760000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.lo)) = N3.frac (-1928306002858098727104006020652583) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745076224187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453947031365 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1453947031365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1751504916454922466849 : Int) * (-1453947031365 : Int) * (552239354100550621160487780352000 : Int) = (-509319074740167372103269235143777 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-509319074740167372103269235143777) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1606813999057 : Int) * (4314369953910551727816310784 : Int) = (966077141948454261706796875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.hi) = N3.frac (966077141948454261706796875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509319074740167372103269235143777 : Int) * 4314369953910551727816310784 + (966077141948454261706796875 : Int) * 552239354100550621160487780352000) * (552239354100550621160487780352000 : Int) = (-385661200570765226604799235143777 : Int) * 552239354100550621160487780352000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.hi)) = N3.frac (-385661200570765226604799235143777) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-767853596927 : Int) * 2761196770502753105802438901760000 ≤ (-1928306002858098727104006020652583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1014866663984035147341782782574592 rfl
  have hInt80 : (-1928306002858098727104006020652583 : Int) * 1099511627776 < ((-767853596927 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1746330106518717958460656119185407 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.lo))) = N3.frac (-767853596927) 1099511627776 := root129_rdn_cert (-767853596927 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552239354100550621160487780352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-767853596924 : Int)-1) * 552239354100550621160487780352000 < (-385661200570765226604799235143777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38047998943250944178507950850047 rfl
  have hInt84 : (-385661200570765226604799235143777 : Int) * 1099511627776 ≤ (-767853596924 : Int) * 552239354100550621160487780352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514191355157299676981979829501952 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.hi))) = N3.frac (-767853596924) 1099511627776 := root129_rup_cert (-767853596924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P06.g.lo = N3.frac (-767853596927) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-767853596927 : Int) * 1099511627776 = (-767853596927 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.lo))) = q11EdgeS002G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P06.g.hi = N3.frac (-191963399231) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-767853596924 : Int) * 274877906944 = (-191963399231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P06AtanValue.hi))) = q11EdgeS002G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P06.l.lo = N3.frac (745076224185) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745076224185 : Int) * 2199023255552 = (745076224185 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.lo) = q11EdgeS002G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P06.l.hi = N3.frac (745076224187) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745076224187 : Int) * 2199023255552 = (745076224187 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P06LogValue.hi) = q11EdgeS002G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P06.a.lo = N3.frac (1606813999055) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1606813999055 : Int) * 1099511627776 = (1606813999055 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P06AtanValue.lo = q11EdgeS002G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P06.a.hi = N3.frac (1606813999057) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1606813999057 : Int) * 1099511627776 = (1606813999057 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P06AtanValue.hi = q11EdgeS002G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P06_exact : edge (q11EdgeS002G007082X - pinnedEdge 6) q11EdgeS002G007082Y = q11EdgeS002G007082P06 := by
  rw [q11EdgeS002G007082P06U_exact]
  exact q11EdgeS002G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
