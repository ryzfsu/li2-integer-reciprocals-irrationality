/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082P06U : Rat := ((70319314903776796641 : Rat) / 50000595632258045000)
def q11EdgeS000G004082P06LogArgument : Rat := ((4944962226292746203862746694667468882881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082P06AtanArgument : Rat := ((23439771634592265547 : Rat) / 131731105000000000)
theorem q11EdgeS000G004082P06U_exact : q11EdgeS000G004082X - pinnedEdge 6 = q11EdgeS000G004082P06U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (32 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (70319314903776796641 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 6) = N3.frac (70319314903776796641) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P06U = N3.frac (70319314903776796641) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70319314903776796641 : Int) * 50000595632258045000 = (70319314903776796641 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 6) = q11EdgeS000G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P06LogArgument_exact : q11EdgeS000G004082P06U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P06LogArgument := by
  have hBridge1 : q11EdgeS000G004082P06U = N3.frac (70319314903776796641) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70319314903776796641 : Int) * (70319314903776796641 : Int) * (2500059563580582286823785467222025000000 : Int) = (4944806048536525514637746694667468882881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082P06U * q11EdgeS000G004082P06U) = N3.frac (4944806048536525514637746694667468882881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06U ^ 2) = (q11EdgeS000G004082P06U * q11EdgeS000G004082P06U) := pow_two q11EdgeS000G004082P06U
  have hBridge8 : (q11EdgeS000G004082P06U ^ 2) = N3.frac (4944806048536525514637746694667468882881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4944806048536525514637746694667468882881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P06U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P06LogArgument = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 = (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P06U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P06AtanArgument_exact : q11EdgeS000G004082P06U / q11EdgeS000G004082Y = q11EdgeS000G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P06U = N3.frac (70319314903776796641) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70319314903776796641 : Int) * 10000119126451609 * (131731105000000000 : Int) = (23439771634592265547 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P06U / q11EdgeS000G004082Y) = N3.frac (23439771634592265547) (131731105000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P06AtanArgument = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hInt10 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23439771634592265547 : Int) * 131731105000000000 = (23439771634592265547 : Int) * 131731105000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P06U / q11EdgeS000G004082Y) = q11EdgeS000G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P06LogK : Int := 1
def q11EdgeS000G004082P06LogDown : Rat := ((1087382785979 : Rat) / 1099511627776)
def q11EdgeS000G004082P06LogUp : Rat := ((271845696495 : Rat) / 274877906944)
def q11EdgeS000G004082P06LogY : Rat := ((-12128841797 : Rat) / 2186894413755)
theorem q11EdgeS000G004082P06LogK_exact : logRed q11EdgeS000G004082P06LogArgument = q11EdgeS000G004082P06LogK := by
  have hBridge1 : q11EdgeS000G004082P06LogArgument = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-696078875290658194788836936769557100479 : Int) * 4944962226292746203862746694667468882881 + (1376800695061399181631903665367191106064 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P06LogArgument.num = (4944962226292746203862746694667468882881 : Int) ∧ q11EdgeS000G004082P06LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-696078875290658194788836936769557100479) (1376800695061399181631903665367191106064) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 4944962226292746203862746694667468882881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4944962226292746203862746694667468882881 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4944962226292746203862746694667468882881 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4944962226292746203862746694667468882881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (4944962226292746203862746694667468882881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5000119127161164573647570934444050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000119127161164573647570934444049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4944962226292746203862746694667468882881 : Int) * 3 ≤ (4 : Int) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5165589829766419683002043653773793351357 rfl
  have hBridge42 : (q11EdgeS000G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5000119127161164573647570934444050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000119127161164573647570934444049999999 rfl
  have hInt45 : (2 : Int) * 5000119127161164573647570934444050000000 ≤ (4944962226292746203862746694667468882881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4834648424555909464293098215114306648643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4944962226292746203862746694667468882881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G004082P06LogDown_exact : rdn (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK) = q11EdgeS000G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogArgument = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4944962226292746203862746694667468882881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK) = N3.frac (4944962226292746203862746694667468882881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5000119127161164573647570934444050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087382785979 : Int) * 5000119127161164573647570934444050000000 ≤ (4944962226292746203862746694667468882881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2577341083359948358396909950341660502656 rfl
  have hInt18 : (4944962226292746203862746694667468882881 : Int) * 1099511627776 < ((1087382785979 : Int)+1) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2422778043801216215250660984102389497343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK)) = N3.frac (1087382785979) 1099511627776 := root129_rdn_cert (1087382785979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P06LogDown = N3.frac (1087382785979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087382785979 : Int) * 1099511627776 = (1087382785979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK)) = q11EdgeS000G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P06LogUp_exact : rup (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK) = q11EdgeS000G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogArgument = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4944962226292746203862746694667468882881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (4944962226292746203862746694667468882881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK) = N3.frac (4944962226292746203862746694667468882881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5000119127161164573647570934444050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087382785980 : Int)-1) * 5000119127161164573647570934444050000000 < (4944962226292746203862746694667468882881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2577341083359948358396909950341660502655 rfl
  have hInt18 : (4944962226292746203862746694667468882881 : Int) * 1099511627776 ≤ (1087382785980 : Int) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2422778043801216215250660984102389497344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK)) = N3.frac (1087382785980) 1099511627776 := root129_rup_cert (1087382785980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P06LogUp = N3.frac (271845696495) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087382785980 : Int) * 274877906944 = (271845696495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P06LogArgument / pow2z q11EdgeS000G004082P06LogK)) = q11EdgeS000G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P06LogY_exact : logCoordinate q11EdgeS000G004082P06LogDown = q11EdgeS000G004082P06LogY := by
  have hBridge1 : q11EdgeS000G004082P06LogDown = N3.frac (1087382785979) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087382785979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12128841797 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P06LogDown - (1 : Rat)) = N3.frac (-12128841797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087382785979 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186894413755 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P06LogDown + (1 : Rat)) = N3.frac (2186894413755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12128841797 : Int) * 1099511627776 * (2186894413755 : Int) = (-12128841797 : Int) * 1099511627776 * (2186894413755 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P06LogDown - (1 : Rat)) / (q11EdgeS000G004082P06LogDown + (1 : Rat))) = N3.frac (-12128841797) (2186894413755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P06LogDown = ((q11EdgeS000G004082P06LogDown - (1 : Rat)) / (q11EdgeS000G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P06LogDown = N3.frac (-12128841797) (2186894413755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt23 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12128841797 : Int) * 2186894413755 = (-12128841797 : Int) * 2186894413755 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P06LogDown = q11EdgeS000G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P06LogH0 : Rat := ((192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668 : Rat) / 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125)
def q11EdgeS000G004082P06LogH1 : Rat := ((13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127 : Rat) / 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125)
def q11EdgeS000G004082P06LogH2 : Rat := ((1684601388214940226606902156863179603183653938256624795307857090457441884128 : Rat) / 8422821876623632209439976244971176721642057449743403027404086564605751203125)
def q11EdgeS000G004082P06LogH3 : Rat := ((251602143272702744785364561877871414221023853418567 : Rat) / 1761172867086146396710350641238154140529242820048125)
def q11EdgeS000G004082P06LogH4 : Rat := ((5845433658363456261433684 : Rat) / 52607578946041076465200275)
def q11EdgeS000G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P06LogP1 : Rat := ((147108803336654189209 : Rat) / 4782507176912825133200025)
def q11EdgeS000G004082P06LogP2 : Rat := ((21641000019142398712279056765969172045681 : Rat) / 22872374897222680476757800535560443383496660000625)
def q11EdgeS000G004082P06LogP3 : Rat := ((3183581615824548676228451160808487562639830507970764965256329 : Rat) / 109387297099008210512207483700924373008338408438226013342910215124750015625)
def q11EdgeS000G004082P06LogP4 : Rat := ((468332881828521301431293563404540595180169243476533932383275638618059494350753761 : Rat) / 523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625)
def q11EdgeS000G004082P06LogP5 : Rat := ((68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049 : Rat) / 2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625)
def q11EdgeS000G004082P06LogP6 : Rat := ((10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241 : Rat) / 11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625)
theorem q11EdgeS000G004082P06LogH6_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 6 0 = q11EdgeS000G004082P06LogH6 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P06LogH5_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 5 1 = q11EdgeS000G004082P06LogH5 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782507176912825133200025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH6)) = q11EdgeS000G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 5 0 q11EdgeS000G004082P06LogH6 q11EdgeS000G004082P06LogH5 q11EdgeS000G004082P06LogH6_exact hBridge32
theorem q11EdgeS000G004082P06LogH4_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 4 2 = q11EdgeS000G004082P06LogH4 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH4 = N3.frac (5845433658363456261433684) (52607578946041076465200275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (1 : Int) * (52607578946041076465200275 : Int) = (147108803336654189209 : Int) * 4782507176912825133200025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH5) = N3.frac (147108803336654189209) (52607578946041076465200275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52607578946041076465200275 + (147108803336654189209 : Int) * 9) * (52607578946041076465200275 : Int) = (5845433658363456261433684 : Int) * 9 * 52607578946041076465200275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH5)) = N3.frac (5845433658363456261433684) (52607578946041076465200275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5845433658363456261433684 : Int) * 52607578946041076465200275 = (5845433658363456261433684 : Int) * 52607578946041076465200275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH5)) = q11EdgeS000G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 4 1 q11EdgeS000G004082P06LogH5 q11EdgeS000G004082P06LogH4 q11EdgeS000G004082P06LogH5_exact hBridge32
theorem q11EdgeS000G004082P06LogH3_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 3 3 = q11EdgeS000G004082P06LogH3 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH3 = N3.frac (251602143272702744785364561877871414221023853418567) (1761172867086146396710350641238154140529242820048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH4 = N3.frac (5845433658363456261433684) (52607578946041076465200275) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52607578946041076465200275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251596123869449485244335805891164877218463260006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (5845433658363456261433684 : Int) * (251596123869449485244335805891164877218463260006875 : Int) = (859914750465648718393712386648143222941915956 : Int) * 4782507176912825133200025 * 52607578946041076465200275 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH4) = N3.frac (859914750465648718393712386648143222941915956) (251596123869449485244335805891164877218463260006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251596123869449485244335805891164877218463260006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1761172867086146396710350641238154140529242820048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251596123869449485244335805891164877218463260006875 + (859914750465648718393712386648143222941915956 : Int) * 7) * (1761172867086146396710350641238154140529242820048125 : Int) = (251602143272702744785364561877871414221023853418567 : Int) * 7 * 251596123869449485244335805891164877218463260006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH4)) = N3.frac (251602143272702744785364561877871414221023853418567) (1761172867086146396710350641238154140529242820048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1761172867086146396710350641238154140529242820048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1761172867086146396710350641238154140529242820048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251602143272702744785364561877871414221023853418567 : Int) * 1761172867086146396710350641238154140529242820048125 = (251602143272702744785364561877871414221023853418567 : Int) * 1761172867086146396710350641238154140529242820048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH4)) = q11EdgeS000G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 3 2 q11EdgeS000G004082P06LogH4 q11EdgeS000G004082P06LogH3 q11EdgeS000G004082P06LogH4_exact hBridge32
theorem q11EdgeS000G004082P06LogH2_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 2 4 = q11EdgeS000G004082P06LogH2 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH2 = N3.frac (1684601388214940226606902156863179603183653938256624795307857090457441884128) (8422821876623632209439976244971176721642057449743403027404086564605751203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH3 = N3.frac (251602143272702744785364561877871414221023853418567) (1761172867086146396710350641238154140529242820048125) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1761172867086146396710350641238154140529242820048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (251602143272702744785364561877871414221023853418567 : Int) * (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) = (37012890213784718906907868944258855242448307944189827039777536291643503 : Int) * 4782507176912825133200025 * 1761172867086146396710350641238154140529242820048125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH3) = N3.frac (37012890213784718906907868944258855242448307944189827039777536291643503) (8422821876623632209439976244971176721642057449743403027404086564605751203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8422821876623632209439976244971176721642057449743403027404086564605751203125 + (37012890213784718906907868944258855242448307944189827039777536291643503 : Int) * 5) * (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) = (1684601388214940226606902156863179603183653938256624795307857090457441884128 : Int) * 5 * 8422821876623632209439976244971176721642057449743403027404086564605751203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH3)) = N3.frac (1684601388214940226606902156863179603183653938256624795307857090457441884128) (8422821876623632209439976244971176721642057449743403027404086564605751203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1684601388214940226606902156863179603183653938256624795307857090457441884128 : Int) * 8422821876623632209439976244971176721642057449743403027404086564605751203125 = (1684601388214940226606902156863179603183653938256624795307857090457441884128 : Int) * 8422821876623632209439976244971176721642057449743403027404086564605751203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH3)) = q11EdgeS000G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 2 3 q11EdgeS000G004082P06LogH3 q11EdgeS000G004082P06LogH2 q11EdgeS000G004082P06LogH3_exact hBridge32
theorem q11EdgeS000G004082P06LogH1_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 1 5 = q11EdgeS000G004082P06LogH1 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH1 = N3.frac (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127) (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH2 = N3.frac (1684601388214940226606902156863179603183653938256624795307857090457441884128) (8422821876623632209439976244971176721642057449743403027404086564605751203125) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8422821876623632209439976244971176721642057449743403027404086564605751203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (1684601388214940226606902156863179603183653938256624795307857090457441884128 : Int) * (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) = (247819694319566277942546677643005960980329384078707352163682640509549214351326647205349165974752 : Int) * 4782507176912825133200025 * 8422821876623632209439976244971176721642057449743403027404086564605751203125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH2) = N3.frac (247819694319566277942546677643005960980329384078707352163682640509549214351326647205349165974752) (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 + (247819694319566277942546677643005960980329384078707352163682640509549214351326647205349165974752 : Int) * 3) * (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) = (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127 : Int) * 3 * 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH2)) = N3.frac (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127) (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127 : Int) * 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 = (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127 : Int) * 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH2)) = q11EdgeS000G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 1 4 q11EdgeS000G004082P06LogH2 q11EdgeS000G004082P06LogH1 q11EdgeS000G004082P06LogH2_exact hBridge32
theorem q11EdgeS000G004082P06LogH0_exact : hsum (q11EdgeS000G004082P06LogY ^ 2) 0 6 = q11EdgeS000G004082P06LogH0 := by
  have hBridge1 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt2 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge6 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge8 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P06LogH0 = N3.frac (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668) (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P06LogH1 = N3.frac (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127) (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125) := rfl
  have hInt19 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147108803336654189209 : Int) * (13427649844631276631038100193757962602108707155151365050992924973540461180365086818194789857509334127 : Int) * (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) = (1975325500267317652980584822682522614832269888072503277464302923237946013674106761647461570164999273257961501674658835543 : Int) * 4782507176912825133200025 * 40282206074810871194280472941240958788443180477301859030922283872699854893452206474642753525030078125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH1) = N3.frac (1975325500267317652980584822682522614832269888072503277464302923237946013674106761647461570164999273257961501674658835543) (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 + (1975325500267317652980584822682522614832269888072503277464302923237946013674106761647461570164999273257961501674658835543 : Int) * 1) * (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) = (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668 : Int) * 1 * 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH1)) = N3.frac (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668) (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668 : Int) * 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 = (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668 : Int) * 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P06LogY ^ 2) * q11EdgeS000G004082P06LogH1)) = q11EdgeS000G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 0 5 q11EdgeS000G004082P06LogH1 q11EdgeS000G004082P06LogH0 q11EdgeS000G004082P06LogH1_exact hBridge32
theorem q11EdgeS000G004082P06LogP0_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P06LogP0 := by
  have hBridge1 : q11EdgeS000G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P06LogP1_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P06LogP1 := by
  have hBridge1 : q11EdgeS000G004082P06LogP1 = N3.frac (147108803336654189209) (4782507176912825133200025) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (147108803336654189209 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 1 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP0 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147108803336654189209 : Int) * 4782507176912825133200025 = (147108803336654189209 : Int) * 4782507176912825133200025 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP0 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 0 q11EdgeS000G004082P06LogP0 q11EdgeS000G004082P06LogP1 q11EdgeS000G004082P06LogP0_exact hBridge19
theorem q11EdgeS000G004082P06LogP2_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P06LogP2 := by
  have hBridge1 : q11EdgeS000G004082P06LogP2 = N3.frac (21641000019142398712279056765969172045681) (22872374897222680476757800535560443383496660000625) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP1 = N3.frac (147108803336654189209) (4782507176912825133200025) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22872374897222680476757800535560443383496660000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147108803336654189209 : Int) * (147108803336654189209 : Int) * (22872374897222680476757800535560443383496660000625 : Int) = (21641000019142398712279056765969172045681 : Int) * 4782507176912825133200025 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP1 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (21641000019142398712279056765969172045681) (22872374897222680476757800535560443383496660000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22872374897222680476757800535560443383496660000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22872374897222680476757800535560443383496660000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21641000019142398712279056765969172045681 : Int) * 22872374897222680476757800535560443383496660000625 = (21641000019142398712279056765969172045681 : Int) * 22872374897222680476757800535560443383496660000625 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP1 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 1 q11EdgeS000G004082P06LogP1 q11EdgeS000G004082P06LogP2 q11EdgeS000G004082P06LogP1_exact hBridge19
theorem q11EdgeS000G004082P06LogP3_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P06LogP3 := by
  have hBridge1 : q11EdgeS000G004082P06LogP3 = N3.frac (3183581615824548676228451160808487562639830507970764965256329) (109387297099008210512207483700924373008338408438226013342910215124750015625) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP2 = N3.frac (21641000019142398712279056765969172045681) (22872374897222680476757800535560443383496660000625) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (22872374897222680476757800535560443383496660000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109387297099008210512207483700924373008338408438226013342910215124750015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21641000019142398712279056765969172045681 : Int) * (147108803336654189209 : Int) * (109387297099008210512207483700924373008338408438226013342910215124750015625 : Int) = (3183581615824548676228451160808487562639830507970764965256329 : Int) * 22872374897222680476757800535560443383496660000625 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP2 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (3183581615824548676228451160808487562639830507970764965256329) (109387297099008210512207483700924373008338408438226013342910215124750015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109387297099008210512207483700924373008338408438226013342910215124750015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109387297099008210512207483700924373008338408438226013342910215124750015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3183581615824548676228451160808487562639830507970764965256329 : Int) * 109387297099008210512207483700924373008338408438226013342910215124750015625 = (3183581615824548676228451160808487562639830507970764965256329 : Int) * 109387297099008210512207483700924373008338408438226013342910215124750015625 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP2 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 2 q11EdgeS000G004082P06LogP2 q11EdgeS000G004082P06LogP3 q11EdgeS000G004082P06LogP2_exact hBridge19
theorem q11EdgeS000G004082P06LogP4_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P06LogP4 := by
  have hBridge1 : q11EdgeS000G004082P06LogP4 = N3.frac (468332881828521301431293563404540595180169243476533932383275638618059494350753761) (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP3 = N3.frac (3183581615824548676228451160808487562639830507970764965256329) (109387297099008210512207483700924373008338408438226013342910215124750015625) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (109387297099008210512207483700924373008338408438226013342910215124750015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3183581615824548676228451160808487562639830507970764965256329 : Int) * (147108803336654189209 : Int) * (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 : Int) = (468332881828521301431293563404540595180169243476533932383275638618059494350753761 : Int) * 109387297099008210512207483700924373008338408438226013342910215124750015625 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP3 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (468332881828521301431293563404540595180169243476533932383275638618059494350753761) (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (468332881828521301431293563404540595180169243476533932383275638618059494350753761 : Int) * 523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 = (468332881828521301431293563404540595180169243476533932383275638618059494350753761 : Int) * 523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP3 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 3 q11EdgeS000G004082P06LogP3 q11EdgeS000G004082P06LogP4 q11EdgeS000G004082P06LogP3_exact hBridge19
theorem q11EdgeS000G004082P06LogP5_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P06LogP5 := by
  have hBridge1 : q11EdgeS000G004082P06LogP5 = N3.frac (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049) (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP4 = N3.frac (468332881828521301431293563404540595180169243476533932383275638618059494350753761) (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (468332881828521301431293563404540595180169243476533932383275638618059494350753761 : Int) * (147108803336654189209 : Int) * (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 : Int) = (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049 : Int) * 523145533439102223302343804431700763486275071133790377024964725619478634979898785384970825000390625 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP4 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049) (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049 : Int) * 2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 = (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049 : Int) * 2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP4 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 4 q11EdgeS000G004082P06LogP4 q11EdgeS000G004082P06LogP5 q11EdgeS000G004082P06LogP4_exact hBridge19
theorem q11EdgeS000G004082P06LogP6_exact : (q11EdgeS000G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P06LogP6 := by
  have hBridge1 : q11EdgeS000G004082P06LogP6 = N3.frac (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241) (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625) := rfl
  have hBridge2 : q11EdgeS000G004082P06LogP5 = N3.frac (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049) (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625) := rfl
  have hBridge3 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hInt4 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge8 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge10 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge9.trans hBridge8
  have hInt11 : (2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68895889809000446525455030958784197529878314484754635319778059840231395547249156224035606267462365049 : Int) * (147108803336654189209 : Int) * (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 : Int) = (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241 : Int) * 2501947268242394733185560282026463607965933863534274464900268164227497607318378218465527668172437070944355086588281259765625 * 4782507176912825133200025 := rfl
  have hBridge15 : (q11EdgeS000G004082P06LogP5 * (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241) (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241 : Int) * 11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 = (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241 : Int) * 11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 := rfl
  have hBridge19 : (q11EdgeS000G004082P06LogP5 * (q11EdgeS000G004082P06LogY ^ 2)) = q11EdgeS000G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06LogY ^ 2) 5 q11EdgeS000G004082P06LogP5 q11EdgeS000G004082P06LogP6 q11EdgeS000G004082P06LogP5_exact hBridge19
def q11EdgeS000G004082P06LogPositive : QI := ⟨((749927149575 : Rat) / 1099511627776), ((749927149577 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P06LogPositive_exact : logPos q11EdgeS000G004082P06LogArgument q11EdgeS000G004082P06LogK = q11EdgeS000G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P06LogArgument q11EdgeS000G004082P06LogK q11EdgeS000G004082P06LogDown q11EdgeS000G004082P06LogUp q11EdgeS000G004082P06LogY q11EdgeS000G004082P06LogH0 q11EdgeS000G004082P06LogP6 q11EdgeS000G004082P06LogPositive
    q11EdgeS000G004082P06LogDown_exact q11EdgeS000G004082P06LogUp_exact q11EdgeS000G004082P06LogY_exact q11EdgeS000G004082P06LogH0_exact q11EdgeS000G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06LogDown = N3.frac (1087382785979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P06LogUp = N3.frac (271845696495) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G004082P06LogY = N3.frac (-12128841797) (2186894413755) := rfl
  have hBridge7 : q11EdgeS000G004082P06LogH0 = N3.frac (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668) (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125) := rfl
  have hBridge8 : q11EdgeS000G004082P06LogP6 = N3.frac (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241) (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087382785979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087382785978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186894413755 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186894413754 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12128841797 : Int) * 1 < (0 : Int) * 2186894413755 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12128841796 rfl
  have hBridge16 : q11EdgeS000G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P06LogY) = N3.frac (12128841797) (2186894413755) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12128841797) (2186894413755))
  have hInt18 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12128841797 : Int) * (192651914980164661772941122300860380335991739762027206300598112948440553709528796928607277910847819461988599628799331660788668 : Int) * (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) = (-2336644598683511575654016407782764190080493516672422413229836138428372693801956269362817177323485872396877379915280018773039022422356396 : Int) * 2186894413755 * 192649939654664394455288141716037697813376907492139133797320648645517315763515122821845630449277654462715341667297657001953125 := rfl
  have hBridge22 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0) = N3.frac (-2336644598683511575654016407782764190080493516672422413229836138428372693801956269362817177323485872396877379915280018773039022422356396) (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2336644598683511575654016407782764190080493516672422413229836138428372693801956269362817177323485872396877379915280018773039022422356396 : Int) * (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) = (-4673289197367023151308032815565528380160987033344844826459672276856745387603912538725634354646971744793754759830560037546078044844712792 : Int) * 1 * 421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) = N3.frac (-4673289197367023151308032815565528380160987033344844826459672276856745387603912538725634354646971744793754759830560037546078044844712792) (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26167461735870178843614581923099478765436632335696000833616034849814106165469994347200848021470401442866948497312336732082412368939828786335001126526795654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12128841797 : Int) * (10135191904616044238306849830420710261155443495332700665890664953643169019315537861783615406297769355826727650492674556241 : Int) * (26167461735870178843614581923099478765436632335696000833616034849814106165469994347200848021470401442866948497312336732082412368939828786335001126526795654296875 : Int) = (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 2186894413755 * 11965580766626690067277350039260939611625695313767579171972356479276888172111281431700667361180184049963051206345659574965240624006785148437744140625 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) = N3.frac (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077) (26167461735870178843614581923099478765436632335696000833616034849814106165469994347200848021470401442866948497312336732082412368939828786335001126526795654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186894413755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12128841797 : Int) * (-12128841797 : Int) * (4782507176912825133200025 : Int) = (147108803336654189209 : Int) * 2186894413755 * 2186894413755 := rfl
  have hBridge37 : (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) = N3.frac (147108803336654189209) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P06LogY ^ 2) = (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogY) := pow_two q11EdgeS000G004082P06LogY
  have hBridge39 : (q11EdgeS000G004082P06LogY ^ 2) = N3.frac (147108803336654189209) (4782507176912825133200025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782507176912825133200025 - (147108803336654189209 : Int) * 1) * (4782507176912825133200025 : Int) = (4782360068109488479010816 : Int) * 1 * 4782507176912825133200025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2)) = N3.frac (4782360068109488479010816) (4782507176912825133200025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26167461735870178843614581923099478765436632335696000833616034849814106165469994347200848021470401442866948497312336732082412368939828786335001126526795654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782507176912825133200025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26166656830861169231986272176878323454737346756019399499163492228488978152775224808911366234990865157348383689714845059676510776822882278860704133939200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782360068109488479010816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 4782507176912825133200025 * (26166656830861169231986272176878323454737346756019399499163492228488978152775224808911366234990865157348383689714845059676510776822882278860704133939200000000000 : Int) = (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 26167461735870178843614581923099478765436632335696000833616034849814106165469994347200848021470401442866948497312336732082412368939828786335001126526795654296875 * (4782360068109488479010816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))) = N3.frac (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077) (26166656830861169231986272176878323454737346756019399499163492228488978152775224808911366234990865157348383689714845059676510776822882278860704133939200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26166656830861169231986272176878323454737346756019399499163492228488978152775224808911366234990865157348383689714845059676510776822882278860704133939200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * (13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 : Int) = (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 1 * 26166656830861169231986272176878323454737346756019399499163492228488978152775224808911366234990865157348383689714845059676510776822882278860704133939200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2)))) = N3.frac (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077) (13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271845696495 : Int) * 1099511627776 - (1087382785979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087382785979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087382785979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087382785979 : Int) = (1 : Int) * 1099511627776 * (1087382785979 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) / q11EdgeS000G004082P06LogDown) = N3.frac (1) (1087382785979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4673289197367023151308032815565528380160987033344844826459672276856745387603912538725634354646971744793754759830560037546078044844712792 : Int) * 13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 - (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375) * (28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000 : Int) = (-319276452060221336929206436989690718489104176533950975388948489783259157336502008144607426537529740689953545927151768769597575799630184630340401230418872204859 : Int) * 421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 * 13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) = N3.frac (-319276452060221336929206436989690718489104176533950975388948489783259157336502008144607426537529740689953545927151768769597575799630184630340401230418872204859) (28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-319276452060221336929206436989690718489104176533950975388948489783259157336502008144607426537529740689953545927151768769597575799630184630340401230418872204859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000) * (1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000 : Int) = (958584101349118025454675996148925599033408808621590161997309152971371920630650350321167196041605954675886068571046566418443097573088597171918143807420660955562743680273 : Int) * 28783322513947286155184899394566155800211081431621339449079841451337875968052747289802502858489951673083222058686329565644161854505170506746774547333120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogK : Rat) * L2.lo)) = N3.frac (958584101349118025454675996148925599033408808621590161997309152971371920630650350321167196041605954675886068571046566418443097573088597171918143807420660955562743680273) (1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4673289197367023151308032815565528380160987033344844826459672276856745387603912538725634354646971744793754759830560037546078044844712792 : Int) * 13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 + (122928139193323114594377148734609072709928928580263034257344429321870335825009795949537123509677521990816979817031158800054268005077 : Int) * 421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375) * (47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000 : Int) = (-532127420100368894882010727414678176730804120531152534927780949765953119305574429020486562535500438433184072915314042211694131733392455725672170850300154970867 : Int) * 421305076841023418063569433237697620841064737506876478276585046909394925065353624741556921308481433419461326620949433864371350186865234375 * 13083328415430584615993136088439161727368673378009699749581746114244489076387612404455683117495432578674191844857422529838255388411441139430352066969600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) = N3.frac (-532127420100368894882010727414678176730804120531152534927780949765953119305574429020486562535500438433184072915314042211694131733392455725672170850300154970867) (47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087382785979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-532127420100368894882010727414678176730804120531152534927780949765953119305574429020486562535500438433184072915314042211694131733392455725672170850300154970867 : Int) * 1087382785979 + (1 : Int) * 47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000) * (6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000 : Int) = (-76018202865178824019501309108643677092373667980403538299598912325432019382784780580534263938804129056979390543089683730513032237140410664825288140214307852981 : Int) * 47972204189912143591974832324276926333685135719368899081799735752229793280087912149670838097483252788472036764477215942740269757508617511244624245555200000000000 * 1087382785979 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) / q11EdgeS000G004082P06LogDown)) = N3.frac (-76018202865178824019501309108643677092373667980403538299598912325432019382784780580534263938804129056979390543089683730513032237140410664825288140214307852981) (6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-76018202865178824019501309108643677092373667980403538299598912325432019382784780580534263938804129056979390543089683730513032237140410664825288140214307852981 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000) * (66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000 : Int) = (45646861969067167590652549903221100327986728215636599674562257236564739001798746618617944496127918288929011562592305452530321569845566544560551381305801446472773821427 : Int) * 6853172027130306227424976046325275190526447959909842725971390821747113325726844592810119728211893255496005252068173706105752822501231073034946320793600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) / q11EdgeS000G004082P06LogDown)) + ((q11EdgeS000G004082P06LogK : Rat) * L2.hi)) = N3.frac (45646861969067167590652549903221100327986728215636599674562257236564739001798746618617944496127918288929011562592305452530321569845566544560551381305801446472773821427) (66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749927149575 : Int) * 1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000 ≤ (958584101349118025454675996148925599033408808621590161997309152971371920630650350321167196041605954675886068571046566418443097573088597171918143807420660955562743680273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656106884073147365962477910955545292331395243805291441885423920511187969219204056780226081291418469037676842410815225794000804455432544458377246424599905997623130062848 rfl
  have hInt115 : (958584101349118025454675996148925599033408808621590161997309152971371920630650350321167196041605954675886068571046566418443097573088597171918143807420660955562743680273 : Int) * 1099511627776 < ((749927149575 : Int)+1) * 1405435669626332331796137665750300576182181710528385715287101633366107225002575551259887834887204671537266702084293435822468840552010278649744850944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749328785553184965833659754794755283850786466723094273401677712854919255783371494479661753595786202499589859673478210028468036096577734191367604519400094002376869937151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogK : Rat) * L2.lo))) = N3.frac (749927149575) 1099511627776 := root129_rdn_cert (749927149575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749927149577 : Int)-1) * 66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000 < (45646861969067167590652549903221100327986728215636599674562257236564739001798746618617944496127918288929011562592305452530321569845566544560551381305801446472773821427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31989682868225186030315074800496617040427153691428057815817148493249362073451086931326195528479328031250392349378606769684136705906814135774014379534878063080717156351 rfl
  have hInt119 : (45646861969067167590652549903221100327986728215636599674562257236564739001798746618617944496127918288929011562592305452530321569845566544560551381305801446472773821427 : Int) * 1099511627776 ≤ (749927149577 : Int) * 66925508077444396752197031702395265532484843358494557870814363493624153571551216726661325470819270073203176289728258848688992407238584697606897664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34935825209219210721881956901898648492057689667066500054997215000374791498100129795335129942339942041952783940349652079004855701331770561832883284465121936919282843648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) / q11EdgeS000G004082P06LogDown)) + ((q11EdgeS000G004082P06LogK : Rat) * L2.hi))) = N3.frac (749927149577) 1099511627776 := root129_rup_cert (749927149577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P06LogPositive.lo = N3.frac (749927149575) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G004082P06LogPositive.hi = N3.frac (749927149577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749927149575 : Int) * 1099511627776 = (749927149575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogK : Rat) * L2.lo))) = q11EdgeS000G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749927149577 : Int) * 1099511627776 = (749927149577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P06LogY * q11EdgeS000G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P06LogY) * q11EdgeS000G004082P06LogP6) / ((1 : Rat) - (q11EdgeS000G004082P06LogY ^ 2))))) + ((q11EdgeS000G004082P06LogUp - q11EdgeS000G004082P06LogDown) / q11EdgeS000G004082P06LogDown)) + ((q11EdgeS000G004082P06LogK : Rat) * L2.hi))) = q11EdgeS000G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P06LogValue : QI := ⟨((749927149575 : Rat) / 1099511627776), ((749927149577 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P06LogValue_exact : logI q11EdgeS000G004082P06LogArgument = q11EdgeS000G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P06LogArgument q11EdgeS000G004082P06LogK q11EdgeS000G004082P06LogPositive q11EdgeS000G004082P06LogValue q11EdgeS000G004082P06LogK_exact q11EdgeS000G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06LogArgument = N3.frac (4944962226292746203862746694667468882881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (4944962226292746203862746694667468882881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4944962226292746203862746694667468882880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P06LogPositive.lo = N3.frac (749927149575) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082P06LogPositive.hi = N3.frac (749927149577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082P06LogValue.lo = N3.frac (749927149575) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082P06LogValue.hi = N3.frac (749927149577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749927149575 : Int) * 1099511627776 = (749927149575 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082P06LogPositive.lo = q11EdgeS000G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749927149577 : Int) * 1099511627776 = (749927149577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082P06LogPositive.hi = q11EdgeS000G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P06AtanMagnitude : Rat := ((23439771634592265547 : Rat) / 131731105000000000)
def q11EdgeS000G004082P06AtanReduced : Rat := ((131731105000000000 : Rat) / 23439771634592265547)
def q11EdgeS000G004082P06AtanRatio : Rat := ((131731105000000000 : Rat) / 23439771634592265547)
def q11EdgeS000G004082P06AtanDown : Rat := ((6179236041 : Rat) / 1099511627776)
def q11EdgeS000G004082P06AtanUp : Rat := ((3089618021 : Rat) / 549755813888)
def q11EdgeS000G004082P06AtanIndex : Nat := 0
theorem q11EdgeS000G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P06AtanArgument = q11EdgeS000G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P06AtanArgument = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (0 : Int) * 131731105000000000 ≤ (23439771634592265547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23439771634592265547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P06AtanMagnitude = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23439771634592265547 : Int) * 131731105000000000 = (23439771634592265547 : Int) * 131731105000000000 := rfl
  have hBridge11 : q11EdgeS000G004082P06AtanArgument = q11EdgeS000G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P06AtanMagnitude = q11EdgeS000G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P06AtanMagnitude = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (1 : Int) * 131731105000000000 < (23439771634592265547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23308040529592265546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131731105000000000 * (23439771634592265547 : Int) = (131731105000000000 : Int) * 1 * (23439771634592265547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P06AtanMagnitude) = N3.frac (131731105000000000) (23439771634592265547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P06AtanReduced = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hInt14 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131731105000000000 : Int) * 23439771634592265547 = (131731105000000000 : Int) * 23439771634592265547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P06AtanMagnitude) = q11EdgeS000G004082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P06AtanIndex_exact : atIdx q11EdgeS000G004082P06AtanReduced = q11EdgeS000G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P06AtanReduced = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23439771634592265547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23439771634592265546 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131731105000000000 : Int) * 8 < (1 : Int) * 23439771634592265547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22385922794592265546 rfl
  have hBridge13 : q11EdgeS000G004082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P06AtanIndex]
theorem q11EdgeS000G004082P06AtanRatio_exact : (q11EdgeS000G004082P06AtanReduced - (q11EdgeS000G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P06AtanReduced * ((q11EdgeS000G004082P06AtanIndex : Rat) / 4)) = q11EdgeS000G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P06AtanReduced = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131731105000000000 : Int) * 1 - (0 : Int) * 23439771634592265547) * (23439771634592265547 : Int) = (131731105000000000 : Int) * 23439771634592265547 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P06AtanReduced - ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (131731105000000000) (23439771634592265547) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131731105000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23439771634592265547 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P06AtanReduced * ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P06AtanReduced * ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131731105000000000 : Int) * 1 * (23439771634592265547 : Int) = (131731105000000000 : Int) * 23439771634592265547 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P06AtanReduced - ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P06AtanReduced * ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131731105000000000) (23439771634592265547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P06AtanRatio = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hInt35 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23439771634592265547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131731105000000000 : Int) * 23439771634592265547 = (131731105000000000 : Int) * 23439771634592265547 := rfl
  have hBridge38 : ((q11EdgeS000G004082P06AtanReduced - ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P06AtanReduced * ((q11EdgeS000G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P06AtanDown_exact : rdn q11EdgeS000G004082P06AtanRatio = q11EdgeS000G004082P06AtanDown := by
  have hBridge1 : q11EdgeS000G004082P06AtanRatio = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hInt2 : 0 < (23439771634592265547 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6179236041 : Int) * 23439771634592265547 ≤ (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9999162872135020573 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 < ((6179236041 : Int)+1) * 23439771634592265547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13440608762457244973 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P06AtanRatio) = N3.frac (6179236041) 1099511627776 := root129_rdn_cert (6179236041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179236041 : Int) * 1099511627776 = (6179236041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P06AtanRatio) = q11EdgeS000G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P06AtanUp_exact : rup q11EdgeS000G004082P06AtanRatio = q11EdgeS000G004082P06AtanUp := by
  have hBridge1 : q11EdgeS000G004082P06AtanRatio = N3.frac (131731105000000000) (23439771634592265547) := rfl
  have hInt2 : 0 < (23439771634592265547 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6179236042 : Int)-1) * 23439771634592265547 < (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9999162872135020572 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 ≤ (6179236042 : Int) * 23439771634592265547 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13440608762457244974 rfl
  have hBridge5 : (rup q11EdgeS000G004082P06AtanRatio) = N3.frac (6179236042) 1099511627776 := root129_rup_cert (6179236042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P06AtanUp = N3.frac (3089618021) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179236042 : Int) * 549755813888 = (3089618021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P06AtanRatio) = q11EdgeS000G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P06AtanH0 : Rat := ((90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367 : Rat) / (35 * 2 ^ 400))
def q11EdgeS000G004082P06AtanH1 : Rat := ((74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259 : Rat) / (105 * 2 ^ 320))
def q11EdgeS000G004082P06AtanH2 : Rat := ((12367650438024288498939400823677373169732596799534318513987951237449131207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS000G004082P06AtanH3 : Rat := ((1461465735753460196086675577369798260684638301845 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G004082P06AtanH4 : Rat := ((1208894579012587943780437 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P06AtanP1 : Rat := ((38182958050393353681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P06AtanP2 : Rat := ((1457938285478098616701026891218356249761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P06AtanP3 : Rat := ((55668396394472649066521978115072767078720312531662844720241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P06AtanP4 : Rat := ((2125584044262817779816513294334979172023164055592641948400426097911688212557121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P06AtanP5 : Rat := ((81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P06AtanP6 : Rat := ((3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P06AtanH6_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 6 0 = q11EdgeS000G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P06AtanH5_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 5 1 = q11EdgeS000G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38182958050393353681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH6)) = q11EdgeS000G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 5 0 q11EdgeS000G004082P06AtanH6 q11EdgeS000G004082P06AtanH5 q11EdgeS000G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f21898b8c5781ba6 : q11EdgeS000G004082P06AtanH4 = N3.frac (1208894579012587943780437) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanH4_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 4 2 = q11EdgeS000G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH4 = N3.frac (1208894579012587943780437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f21898b8c5781ba6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-38182958050393353681 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-3471178004581213971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH5) = N3.frac (-3471178004581213971) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-3471178004581213971 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208894579012587943780437 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH5)) = N3.frac (1208894579012587943780437) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208894579012587943780437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208894579012587943780437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH5)) = q11EdgeS000G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 4 1 q11EdgeS000G004082P06AtanH5 q11EdgeS000G004082P06AtanH4 q11EdgeS000G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3edb21a4579e01e : q11EdgeS000G004082P06AtanH3 = N3.frac (1461465735753460196086675577369798260684638301845) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanH3_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 3 3 = q11EdgeS000G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH3 = N3.frac (1461465735753460196086675577369798260684638301845) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3edb21a4579e01e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH4 = N3.frac (1208894579012587943780437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f21898b8c5781ba6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-38182958050393353681 : Int) * (1208894579012587943780437 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-5128796777531731001322192354965567327748733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH4) = N3.frac (-5128796777531731001322192354965567327748733) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-5128796777531731001322192354965567327748733 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461465735753460196086675577369798260684638301845 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH4)) = N3.frac (1461465735753460196086675577369798260684638301845) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461465735753460196086675577369798260684638301845 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461465735753460196086675577369798260684638301845 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH4)) = q11EdgeS000G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 3 2 q11EdgeS000G004082P06AtanH4 q11EdgeS000G004082P06AtanH3 q11EdgeS000G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53b4050cfeb3bc23 : q11EdgeS000G004082P06AtanH2 = N3.frac (12367650438024288498939400823677373169732596799534318513987951237449131207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanH2_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 2 4 = q11EdgeS000G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH2 = N3.frac (12367650438024288498939400823677373169732596799534318513987951237449131207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53b4050cfeb3bc23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH3 = N3.frac (1461465735753460196086675577369798260684638301845) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3edb21a4579e01e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-38182958050393353681 : Int) * (1461465735753460196086675577369798260684638301845 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-55803084880361628736336304611288211958095719002838572658434319841445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH3) = N3.frac (-55803084880361628736336304611288211958095719002838572658434319841445) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-55803084880361628736336304611288211958095719002838572658434319841445 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12367650438024288498939400823677373169732596799534318513987951237449131207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH3)) = N3.frac (12367650438024288498939400823677373169732596799534318513987951237449131207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12367650438024288498939400823677373169732596799534318513987951237449131207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12367650438024288498939400823677373169732596799534318513987951237449131207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH3)) = q11EdgeS000G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 2 3 q11EdgeS000G004082P06AtanH3 q11EdgeS000G004082P06AtanH2 q11EdgeS000G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e97cbf5572ee07f6 : q11EdgeS000G004082P06AtanH1 = N3.frac (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanH1_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 1 5 = q11EdgeS000G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH1 = N3.frac (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e97cbf5572ee07f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH2 = N3.frac (12367650438024288498939400823677373169732596799534318513987951237449131207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53b4050cfeb3bc23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-38182958050393353681 : Int) * (12367650438024288498939400823677373169732596799534318513987951237449131207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-472233477857010393461218727391072364384023200006908098091725923578269376494725987160525422967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH2) = N3.frac (-472233477857010393461218727391072364384023200006908098091725923578269376494725987160525422967) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-472233477857010393461218727391072364384023200006908098091725923578269376494725987160525422967 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH2)) = N3.frac (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH2)) = q11EdgeS000G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 1 4 q11EdgeS000G004082P06AtanH2 q11EdgeS000G004082P06AtanH1 q11EdgeS000G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2441ff7c3017331e : q11EdgeS000G004082P06AtanH0 = N3.frac (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanH0_exact : hsum (-q11EdgeS000G004082P06AtanDown ^ 2) 0 6 = q11EdgeS000G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge8 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (-38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P06AtanH0 = N3.frac (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2441ff7c3017331e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P06AtanH1 = N3.frac (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e97cbf5572ee07f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-38182958050393353681 : Int) * (74758129556798281852645376059752150794001506212882826223852181096006955594192935072842191466511259 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-951495508264366757912492059452401408475122162608602296153056523168890731131758204625762141423654620465047980651864793 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH1) = N3.frac (-951495508264366757912492059452401408475122162608602296153056523168890731131758204625762141423654620465047980651864793) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-951495508264366757912492059452401408475122162608602296153056523168890731131758204625762141423654620465047980651864793 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH1)) = N3.frac (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P06AtanDown ^ 2)) * q11EdgeS000G004082P06AtanH1)) = q11EdgeS000G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P06AtanDown ^ 2) 0 5 q11EdgeS000G004082P06AtanH1 q11EdgeS000G004082P06AtanH0 q11EdgeS000G004082P06AtanH1_exact hBridge33
theorem q11EdgeS000G004082P06AtanP0_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_784472357049a6b9 : q11EdgeS000G004082P06AtanP1 = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP1_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP1 = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_784472357049a6b9
  have hBridge2 : q11EdgeS000G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP0 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38182958050393353681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (38182958050393353681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP0 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 0 q11EdgeS000G004082P06AtanP0 q11EdgeS000G004082P06AtanP1 q11EdgeS000G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e220d7d8fdf5c6d2 : q11EdgeS000G004082P06AtanP2 = N3.frac (1457938285478098616701026891218356249761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP2_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP2 = N3.frac (1457938285478098616701026891218356249761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e220d7d8fdf5c6d2
  have hBridge2 : q11EdgeS000G004082P06AtanP1 = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_784472357049a6b9
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38182958050393353681 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1457938285478098616701026891218356249761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP1 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (1457938285478098616701026891218356249761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1457938285478098616701026891218356249761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1457938285478098616701026891218356249761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP1 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 1 q11EdgeS000G004082P06AtanP1 q11EdgeS000G004082P06AtanP2 q11EdgeS000G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e71fd0cde74a9f30 : q11EdgeS000G004082P06AtanP3 = N3.frac (55668396394472649066521978115072767078720312531662844720241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP3_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP3 = N3.frac (55668396394472649066521978115072767078720312531662844720241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e71fd0cde74a9f30
  have hBridge2 : q11EdgeS000G004082P06AtanP2 = N3.frac (1457938285478098616701026891218356249761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e220d7d8fdf5c6d2
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1457938285478098616701026891218356249761 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (55668396394472649066521978115072767078720312531662844720241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP2 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (55668396394472649066521978115072767078720312531662844720241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55668396394472649066521978115072767078720312531662844720241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (55668396394472649066521978115072767078720312531662844720241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP2 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 2 q11EdgeS000G004082P06AtanP2 q11EdgeS000G004082P06AtanP3 q11EdgeS000G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01c2b5af92af717d : q11EdgeS000G004082P06AtanP4 = N3.frac (2125584044262817779816513294334979172023164055592641948400426097911688212557121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP4_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP4 = N3.frac (2125584044262817779816513294334979172023164055592641948400426097911688212557121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01c2b5af92af717d
  have hBridge2 : q11EdgeS000G004082P06AtanP3 = N3.frac (55668396394472649066521978115072767078720312531662844720241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e71fd0cde74a9f30
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55668396394472649066521978115072767078720312531662844720241 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2125584044262817779816513294334979172023164055592641948400426097911688212557121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP3 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (2125584044262817779816513294334979172023164055592641948400426097911688212557121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2125584044262817779816513294334979172023164055592641948400426097911688212557121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2125584044262817779816513294334979172023164055592641948400426097911688212557121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP3 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 3 q11EdgeS000G004082P06AtanP3 q11EdgeS000G004082P06AtanP4 q11EdgeS000G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bbfec37b75df0d69 : q11EdgeS000G004082P06AtanP5 = N3.frac (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP5_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP5 = N3.frac (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbfec37b75df0d69
  have hBridge2 : q11EdgeS000G004082P06AtanP4 = N3.frac (2125584044262817779816513294334979172023164055592641948400426097911688212557121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01c2b5af92af717d
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2125584044262817779816513294334979172023164055592641948400426097911688212557121 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP4 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP4 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 4 q11EdgeS000G004082P06AtanP4 q11EdgeS000G004082P06AtanP5 q11EdgeS000G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deabc2d59dcc1f67 : q11EdgeS000G004082P06AtanP6 = N3.frac (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanP6_exact : (q11EdgeS000G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P06AtanP6 = N3.frac (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deabc2d59dcc1f67
  have hBridge2 : q11EdgeS000G004082P06AtanP5 = N3.frac (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbfec37b75df0d69
  have hBridge3 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179236041 : Int) * (6179236041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38182958050393353681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P06AtanDown ^ 2) = (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanDown) := pow_two q11EdgeS000G004082P06AtanDown
  have hBridge10 : (q11EdgeS000G004082P06AtanDown ^ 2) = N3.frac (38182958050393353681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81161086394672620769613710119982885381896307267335359202977988645605503292330063343107703968112401 : Int) * (38182958050393353681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P06AtanP5 * (q11EdgeS000G004082P06AtanDown ^ 2)) = N3.frac (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P06AtanP5 * (q11EdgeS000G004082P06AtanDown ^ 2)) = q11EdgeS000G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P06AtanDown ^ 2) 5 q11EdgeS000G004082P06AtanP5 q11EdgeS000G004082P06AtanP6 q11EdgeS000G004082P06AtanP5_exact hBridge19
def q11EdgeS000G004082P06AtanSeries : QI := ⟨((8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Rat) / (455 * 2 ^ 520)), ((8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G004082P06AtanShifted : QI := ⟨((8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Rat) / (455 * 2 ^ 520)), ((8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G004082P06AtanPositive : QI := ⟨((46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Rat) / (8678436279296875 * 2 ^ 520)), ((46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS000G004082P06AtanValue : QI := ⟨((1720929655191 : Rat) / 1099511627776), ((1720929655193 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4fe3855d7396b4f : q11EdgeS000G004082P06AtanSeries.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22dddc3f9901f6d7 : q11EdgeS000G004082P06AtanSeries.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanSeries_exact : atser q11EdgeS000G004082P06AtanRatio = q11EdgeS000G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P06AtanRatio q11EdgeS000G004082P06AtanDown q11EdgeS000G004082P06AtanUp q11EdgeS000G004082P06AtanH0 q11EdgeS000G004082P06AtanP6 q11EdgeS000G004082P06AtanSeries
    q11EdgeS000G004082P06AtanDown_exact q11EdgeS000G004082P06AtanUp_exact q11EdgeS000G004082P06AtanH0_exact q11EdgeS000G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06AtanDown = N3.frac (6179236041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P06AtanUp = N3.frac (3089618021) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P06AtanH0 = N3.frac (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2441ff7c3017331e
  have hBridge7 : q11EdgeS000G004082P06AtanP6 = N3.frac (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deabc2d59dcc1f67
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6179236041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6179236041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (6179236041 : Int) * (90377794237533536271199258528045963200131227626860214346776924422399497879858310053832961602663400445636145971065510403367 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (558465723458649342273175208588978225110810577681469536160589243578024084999523557457997286528946805625290334356744945056545814150047 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) = N3.frac (558465723458649342273175208588978225110810577681469536160589243578024084999523557457997286528946805625290334356744945056545814150047) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6179236041 : Int) * (3098970357132135434417022502385811585078667149460546158952903390132479867055900824577619866729228926403093369555098081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) = N3.frac (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat)) = N3.frac (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((558465723458649342273175208588978225110810577681469536160589243578024084999523557457997286528946805625290334356744945056545814150047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) - ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat))) = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((558465723458649342273175208588978225110810577681469536160589243578024084999523557457997286528946805625290334356744945056545814150047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19149269320781532675642857270650415433553437870189340532945895449897703359218710936951647282490868170169731043042994197405137321 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (8776867221966018440882328659371088327014144392910997908163931554848724552051715354327374380978081987271323624831051810909405754652071364969792351726400479771 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) + ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat))) = N3.frac (8776867221966018440882328659371088327014144392910997908163931554848724552051715354327374380978081987271323624831051810909405754652071364969792351726400479771) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3089618021 : Int) * 1099511627776 - (6179236041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P06AtanUp - q11EdgeS000G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((8776867221966018440882328659371088327014144392910997908163931554848724552051715354327374380978081987271323624831051810909405754652071364969792351726400479771 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) + ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P06AtanUp - q11EdgeS000G004082P06AtanDown)) = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P06AtanSeries.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fe3855d7396b4f
  have hBridge52 : q11EdgeS000G004082P06AtanSeries.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dddc3f9901f6d7
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) - ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat))) = q11EdgeS000G004082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanH0) + ((q11EdgeS000G004082P06AtanDown * q11EdgeS000G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P06AtanUp - q11EdgeS000G004082P06AtanDown)) = q11EdgeS000G004082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3bd5eb742209fc0 : q11EdgeS000G004082P06AtanShifted.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b399f7f5585aa46a : q11EdgeS000G004082P06AtanShifted.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanShifted_exact : atanS q11EdgeS000G004082P06AtanReduced = q11EdgeS000G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P06AtanReduced q11EdgeS000G004082P06AtanRatio q11EdgeS000G004082P06AtanIndex q11EdgeS000G004082P06AtanSeries q11EdgeS000G004082P06AtanShifted
    q11EdgeS000G004082P06AtanIndex_exact q11EdgeS000G004082P06AtanRatio_exact q11EdgeS000G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06AtanSeries.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fe3855d7396b4f
  have hBridge5 : q11EdgeS000G004082P06AtanSeries.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dddc3f9901f6d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P06AtanSeries.lo) = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P06AtanSeries.hi) = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P06AtanShifted.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3bd5eb742209fc0
  have hBridge17 : q11EdgeS000G004082P06AtanShifted.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b399f7f5585aa46a
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P06AtanSeries.lo) = q11EdgeS000G004082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P06AtanSeries.hi) = q11EdgeS000G004082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0112d2a94257b679 : q11EdgeS000G004082P06AtanPositive.lo = N3.frac (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e25f26d35c722a42 : q11EdgeS000G004082P06AtanPositive.hi = N3.frac (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P06AtanPositive_exact : atanP q11EdgeS000G004082P06AtanMagnitude = q11EdgeS000G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P06AtanMagnitude q11EdgeS000G004082P06AtanReduced q11EdgeS000G004082P06AtanShifted q11EdgeS000G004082P06AtanPositive
    q11EdgeS000G004082P06AtanReduced_exact q11EdgeS000G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06AtanMagnitude = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (1 : Int) * 131731105000000000 < (23439771634592265547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23308040529592265546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P06AtanShifted.lo = N3.frac (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3bd5eb742209fc0
  have hBridge24 : q11EdgeS000G004082P06AtanShifted.hi = N3.frac (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b399f7f5585aa46a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (8776867223386414031276105124649715066570035062026610063076493428489640968681259495490367738132821264165212471708773064569645768069500193903868521540762509851 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P06AtanShifted.hi) = N3.frac (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (8776867221966018440882328658030639474559437105615997899218402474499983901138461517021161699485242752126013859244436501135044982740190191956782757908040867301 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P06AtanShifted.lo) = N3.frac (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P06AtanPositive.lo = N3.frac (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0112d2a94257b679
  have hBridge46 : q11EdgeS000G004082P06AtanPositive.hi = N3.frac (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e25f26d35c722a42
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P06AtanShifted.hi) = q11EdgeS000G004082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P06AtanShifted.lo) = q11EdgeS000G004082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P06AtanValue_exact : atanI q11EdgeS000G004082P06AtanArgument = q11EdgeS000G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P06AtanArgument q11EdgeS000G004082P06AtanMagnitude q11EdgeS000G004082P06AtanPositive q11EdgeS000G004082P06AtanValue
    q11EdgeS000G004082P06AtanMagnitude_exact q11EdgeS000G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06AtanArgument = N3.frac (23439771634592265547) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (0 : Int) * 131731105000000000 ≤ (23439771634592265547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23439771634592265547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P06AtanPositive.lo = N3.frac (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0112d2a94257b679
  have hBridge10 : q11EdgeS000G004082P06AtanPositive.hi = N3.frac (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e25f26d35c722a42
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1720929655191 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 735743096680064318363569268790301971763105400904766450632585811580658620732614493052844287495158477278069982664220128477653162216944271527633201317142627401502522605568 rfl
  have hInt13 : (46623247024749348438019612073799202414645943680555980148198449406539105423968600747234396403934675561456503118703067573364452432817432114098194288856804192326620743863374993 : Int) * 1099511627776 < ((1720929655191 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29787118788758210952801662671862361983199679513590984817847318863863236888661805834944704995878232671595790755578132426055399381405340132513761967862004457372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P06AtanPositive.lo) = N3.frac (1720929655191) 1099511627776 := root129_rdn_cert (1720929655191 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1720929655193 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 735906857142213801961821803334951394341355859221891755619566119404615835605925115919200535142787853919971478987782554092493112788785645125121988081495210893466849509375 rfl
  have hInt17 : (46623247024776440334042456079479623178478083842363339785430315739697649334390525341413411781165556532818209093352816206171636181816782079727091231471977519293608410130410351 : Int) * 1099511627776 ≤ (1720929655193 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29787118624997748803318064419327817333777101263132667692542331883555412931446932524321838639630585042219148854081808863629784541454768291140164479075240104789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS000G004082P06AtanPositive.hi) = N3.frac (1720929655193) 1099511627776 := root129_rup_cert (1720929655193 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P06AtanValue.lo = N3.frac (1720929655191) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082P06AtanValue.hi = N3.frac (1720929655193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720929655191 : Int) * 1099511627776 = (1720929655191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P06AtanPositive.lo) = q11EdgeS000G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720929655193 : Int) * 1099511627776 = (1720929655193 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P06AtanPositive.hi) = q11EdgeS000G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P06 : EV := ⟨⟨((-502690239687 : Rat) / 549755813888), ((-1005380479371 : Rat) / 1099511627776)⟩, ⟨((749927149575 : Rat) / 2199023255552), ((749927149577 : Rat) / 2199023255552)⟩, ⟨((1720929655191 : Rat) / 1099511627776), ((1720929655193 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082P06AtU_exact : edge q11EdgeS000G004082P06U q11EdgeS000G004082Y = q11EdgeS000G004082P06 := by
  refine q11Edge082_exact q11EdgeS000G004082P06U q11EdgeS000G004082Y q11EdgeS000G004082P06LogArgument q11EdgeS000G004082P06AtanArgument q11EdgeS000G004082P06LogValue q11EdgeS000G004082P06AtanValue q11EdgeS000G004082P06
    q11EdgeS000G004082P06LogArgument_exact q11EdgeS000G004082P06AtanArgument_exact q11EdgeS000G004082P06LogValue_exact q11EdgeS000G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P06U = N3.frac (70319314903776796641) (50000595632258045000) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (50000595632258045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000595632258044999 rfl
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (70319314903776796641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70319314903776796641 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P06LogValue.lo = N3.frac (749927149575) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082P06LogValue.hi = N3.frac (749927149577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749927149575 : Int) * (2199023255552 : Int) = (749927149575 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) = N3.frac (749927149575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749927149577 : Int) * (2199023255552 : Int) = (749927149577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) = N3.frac (749927149577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P06AtanValue.lo = N3.frac (1720929655191) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082P06AtanValue.hi = N3.frac (1720929655193) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749927149575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449096105977 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449096105977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70319314903776796641 : Int) * (-1449096105977 : Int) * (109952472586787197904842915840000 : Int) = (-101899445402033376462840113623257 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-101899445402033376462840113623257) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1720929655191 : Int) * (171800738416854996726317056 : Int) = (2125312172864807025515625 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.lo) = N3.frac (2125312172864807025515625) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101899445402033376462840113623257 : Int) * 171800738416854996726317056 + (2125312172864807025515625 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (-100539245611399899966510113623257 : Int) * 109952472586787197904842915840000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.lo)) = N3.frac (-100539245611399899966510113623257) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749927149577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449096105975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449096105975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4398098903471487916193716633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (70319314903776796641 : Int) * (-1449096105975 : Int) * (4398098903471487916193716633600 : Int) = (-4075977816075709513321302401199 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4075977816075709513321302401199) (4398098903471487916193716633600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1720929655193 : Int) * (171800738416854996726317056 : Int) = (2125312172867276983734375 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.hi) = N3.frac (2125312172867276983734375) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4398098903471487916193716633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4398098903471487916193716633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4075977816075709513321302401199 : Int) * 171800738416854996726317056 + (2125312172867276983734375 : Int) * 4398098903471487916193716633600) * (4398098903471487916193716633600 : Int) = (-4021569824450307222537702401199 : Int) * 4398098903471487916193716633600 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.hi)) = N3.frac (-4021569824450307222537702401199) (4398098903471487916193716633600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1005380479374 : Int) * 109952472586787197904842915840000 ≤ (-100539245611399899966510113623257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99338493836076247513120603373568 rfl
  have hInt80 : (-100539245611399899966510113623257 : Int) * 1099511627776 < ((-1005380479374 : Int)+1) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10613978750710950391722312466431 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.lo))) = N3.frac (-1005380479374) 1099511627776 := root129_rdn_cert (-1005380479374 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4398098903471487916193716633600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1005380479371 : Int)-1) * 4398098903471487916193716633600 < (-4021569824450307222537702401199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1432217441225550029721777995775 rfl
  have hInt84 : (-4021569824450307222537702401199 : Int) * 1099511627776 ≤ (-1005380479371 : Int) * 4398098903471487916193716633600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2965881462245937886471938637824 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.hi))) = N3.frac (-1005380479371) 1099511627776 := root129_rup_cert (-1005380479371 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P06.g.lo = N3.frac (-502690239687) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1005380479374 : Int) * 549755813888 = (-502690239687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.lo))) = q11EdgeS000G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P06.g.hi = N3.frac (-1005380479371) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1005380479371 : Int) * 1099511627776 = (-1005380479371 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P06AtanValue.hi))) = q11EdgeS000G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P06.l.lo = N3.frac (749927149575) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749927149575 : Int) * 2199023255552 = (749927149575 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.lo) = q11EdgeS000G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P06.l.hi = N3.frac (749927149577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749927149577 : Int) * 2199023255552 = (749927149577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P06LogValue.hi) = q11EdgeS000G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P06.a.lo = N3.frac (1720929655191) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720929655191 : Int) * 1099511627776 = (1720929655191 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082P06AtanValue.lo = q11EdgeS000G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P06.a.hi = N3.frac (1720929655193) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720929655193 : Int) * 1099511627776 = (1720929655193 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082P06AtanValue.hi = q11EdgeS000G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P06_exact : edge (q11EdgeS000G004082X - pinnedEdge 6) q11EdgeS000G004082Y = q11EdgeS000G004082P06 := by
  rw [q11EdgeS000G004082P06U_exact]
  exact q11EdgeS000G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
