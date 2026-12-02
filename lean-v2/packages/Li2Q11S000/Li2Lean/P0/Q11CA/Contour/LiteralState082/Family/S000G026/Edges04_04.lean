/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082P04U : Rat := ((331205602176389494619 : Rat) / 200082645882704405000)
def q11EdgeS000G026082P04LogArgument : Rat := ((109783831567722815586736565087946229955161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082P04AtanArgument : Rat := ((331205602176389494619 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082P04U_exact : q11EdgeS000G026082X - pinnedEdge 4 = q11EdgeS000G026082P04U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (24 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (331205602176389494619 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 4) = N3.frac (331205602176389494619) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P04U = N3.frac (331205602176389494619) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331205602176389494619 : Int) * 200082645882704405000 = (331205602176389494619 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 4) = q11EdgeS000G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P04LogArgument_exact : q11EdgeS000G026082P04U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P04LogArgument := by
  have hBridge1 : q11EdgeS000G026082P04U = N3.frac (331205602176389494619) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331205602176389494619 : Int) * (331205602176389494619 : Int) * (40033065183423689990269516606404025000000 : Int) = (109697150913024781534636565087946229955161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082P04U * q11EdgeS000G026082P04U) = N3.frac (109697150913024781534636565087946229955161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04U ^ 2) = (q11EdgeS000G026082P04U * q11EdgeS000G026082P04U) := pow_two q11EdgeS000G026082P04U
  have hBridge8 : (q11EdgeS000G026082P04U ^ 2) = N3.frac (109697150913024781534636565087946229955161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((109697150913024781534636565087946229955161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P04U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P04LogArgument = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 = (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P04U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P04AtanArgument_exact : q11EdgeS000G026082P04U / q11EdgeS000G026082Y = q11EdgeS000G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P04U = N3.frac (331205602176389494619) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (331205602176389494619 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (331205602176389494619 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P04U / q11EdgeS000G026082Y) = N3.frac (331205602176389494619) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P04AtanArgument = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (331205602176389494619 : Int) * 9310244610000000000 = (331205602176389494619 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P04U / q11EdgeS000G026082Y) = q11EdgeS000G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P04LogK : Int := 2
def q11EdgeS000G026082P04LogDown : Rat := ((376902813953 : Rat) / 549755813888)
def q11EdgeS000G026082P04LogUp : Rat := ((753805627907 : Rat) / 1099511627776)
def q11EdgeS000G026082P04LogY : Rat := ((-172852999935 : Rat) / 926658627841)
theorem q11EdgeS000G026082P04LogK_exact : logRed q11EdgeS000G026082P04LogArgument = q11EdgeS000G026082P04LogK := by
  have hBridge1 : q11EdgeS000G026082P04LogArgument = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14391344156048162056487305910981006334441 : Int) * 109783831567722815586736565087946229955161 + (-39465798974466756395207750952262362292016 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P04LogArgument.num = (109783831567722815586736565087946229955161 : Int) ∧ q11EdgeS000G026082P04LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (14391344156048162056487305910981006334441) (-39465798974466756395207750952262362292016) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 109783831567722815586736565087946229955161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (109783831567722815586736565087946229955161 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 109783831567722815586736565087946229955161 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109783831567722815586736565087946229955161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P04LogArgument / pow2z (2 : Int)) = N3.frac (109783831567722815586736565087946229955161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160132260733694759961078066425616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160132260733694759961078066425616099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (109783831567722815586736565087946229955161 : Int) * 3 ≤ (4 : Int) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311177548231610593084102570438625710134517 rfl
  have hBridge42 : (q11EdgeS000G026082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160132260733694759961078066425616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160132260733694759961078066425616099999999 rfl
  have hInt45 : (2 : Int) * 160132260733694759961078066425616100000000 ≤ (109783831567722815586736565087946229955161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9086973235778926838053562412606489865483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109783831567722815586736565087946229955161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G026082P04LogDown_exact : rdn (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK) = q11EdgeS000G026082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogArgument = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109783831567722815586736565087946229955161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK) = N3.frac (109783831567722815586736565087946229955161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753805627906 : Int) * 160132260733694759961078066425616100000000 ≤ (109783831567722815586736565087946229955161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143040163544185212900810591358596002151936 rfl
  have hInt18 : (109783831567722815586736565087946229955161 : Int) * 1099511627776 < ((753805627906 : Int)+1) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17092097189509547060267475067020097848063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK)) = N3.frac (753805627906) 1099511627776 := root129_rdn_cert (753805627906 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P04LogDown = N3.frac (376902813953) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753805627906 : Int) * 549755813888 = (376902813953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK)) = q11EdgeS000G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P04LogUp_exact : rup (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK) = q11EdgeS000G026082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogArgument = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109783831567722815586736565087946229955161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (109783831567722815586736565087946229955161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK) = N3.frac (109783831567722815586736565087946229955161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753805627907 : Int)-1) * 160132260733694759961078066425616100000000 < (109783831567722815586736565087946229955161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143040163544185212900810591358596002151935 rfl
  have hInt18 : (109783831567722815586736565087946229955161 : Int) * 1099511627776 ≤ (753805627907 : Int) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17092097189509547060267475067020097848064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK)) = N3.frac (753805627907) 1099511627776 := root129_rup_cert (753805627907 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P04LogUp = N3.frac (753805627907) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753805627907 : Int) * 1099511627776 = (753805627907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P04LogArgument / pow2z q11EdgeS000G026082P04LogK)) = q11EdgeS000G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P04LogY_exact : logCoordinate q11EdgeS000G026082P04LogDown = q11EdgeS000G026082P04LogY := by
  have hBridge1 : q11EdgeS000G026082P04LogDown = N3.frac (376902813953) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376902813953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172852999935 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P04LogDown - (1 : Rat)) = N3.frac (-172852999935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376902813953 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926658627841 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P04LogDown + (1 : Rat)) = N3.frac (926658627841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172852999935 : Int) * 549755813888 * (926658627841 : Int) = (-172852999935 : Int) * 549755813888 * (926658627841 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P04LogDown - (1 : Rat)) / (q11EdgeS000G026082P04LogDown + (1 : Rat))) = N3.frac (-172852999935) (926658627841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P04LogDown = ((q11EdgeS000G026082P04LogDown - (1 : Rat)) / (q11EdgeS000G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P04LogDown = N3.frac (-172852999935) (926658627841) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt23 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172852999935 : Int) * 926658627841 = (-172852999935 : Int) * 926658627841 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P04LogDown = q11EdgeS000G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P04LogH0 : Rat := ((472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476 : Rat) / 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401)
def q11EdgeS000G026082P04LogH1 : Rat := ((555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081 : Rat) / 1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563)
def q11EdgeS000G026082P04LogH2 : Rat := ((649341913804468190469794770955979196897858552987901543870615302929704416 : Rat) / 3165837699188473856948013942342326123003926091955185205942941113223155205)
def q11EdgeS000G026082P04LogH3 : Rat := ((757882140896393553706251117151081138311246080261 : Rat) / 5161514298160029807277463656866034657956510366727)
def q11EdgeS000G026082P04LogH4 : Rat := ((883141979486597848506556 : Rat) / 7728265912969484462891529)
def q11EdgeS000G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P04LogP1 : Rat := ((29878159586529110004225 : Rat) / 858696212552164940321281)
def q11EdgeS000G026082P04LogP2 : Rat := ((892704420278101357685847325898270979517850625 : Rat) / 737359185451432829611066236695147808279501480961)
def q11EdgeS000G026082P04LogP3 : Rat := ((26672365132669065705606036441860028042335617419352726082656668890625 : Rat) / 633167539837694771389602788468465224600785218391037041188588222644631041)
def q11EdgeS000G026082P04LogP4 : Rat := ((796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625 : Rat) / 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521)
def q11EdgeS000G026082P04LogP5 : Rat := ((23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625 : Rat) / 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401)
def q11EdgeS000G026082P04LogP6 : Rat := ((711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625 : Rat) / 400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681)
theorem q11EdgeS000G026082P04LogH6_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 6 0 = q11EdgeS000G026082P04LogH6 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P04LogH5_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 5 1 = q11EdgeS000G026082P04LogH5 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858696212552164940321281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH6)) = q11EdgeS000G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 5 0 q11EdgeS000G026082P04LogH6 q11EdgeS000G026082P04LogH5 q11EdgeS000G026082P04LogH6_exact hBridge32
theorem q11EdgeS000G026082P04LogH4_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 4 2 = q11EdgeS000G026082P04LogH4 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH4 = N3.frac (883141979486597848506556) (7728265912969484462891529) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (1 : Int) * (858696212552164940321281 : Int) = (2716196326048100909475 : Int) * 858696212552164940321281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH5) = N3.frac (2716196326048100909475) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7728265912969484462891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 858696212552164940321281 + (2716196326048100909475 : Int) * 9) * (7728265912969484462891529 : Int) = (883141979486597848506556 : Int) * 9 * 858696212552164940321281 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH5)) = N3.frac (883141979486597848506556) (7728265912969484462891529) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7728265912969484462891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7728265912969484462891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (883141979486597848506556 : Int) * 7728265912969484462891529 = (883141979486597848506556 : Int) * 7728265912969484462891529 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH5)) = q11EdgeS000G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 4 1 q11EdgeS000G026082P04LogH5 q11EdgeS000G026082P04LogH4 q11EdgeS000G026082P04LogH5_exact hBridge32
theorem q11EdgeS000G026082P04LogH3_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 3 3 = q11EdgeS000G026082P04LogH3 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH3 = N3.frac (757882140896393553706251117151081138311246080261) (5161514298160029807277463656866034657956510366727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH4 = N3.frac (883141979486597848506556) (7728265912969484462891529) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7728265912969484462891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (883141979486597848506556 : Int) * (737359185451432829611066236695147808279501480961 : Int) = (2931850777851532013597840065133332861677799900 : Int) * 858696212552164940321281 * 7728265912969484462891529 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH4) = N3.frac (2931850777851532013597840065133332861677799900) (737359185451432829611066236695147808279501480961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5161514298160029807277463656866034657956510366727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 737359185451432829611066236695147808279501480961 + (2931850777851532013597840065133332861677799900 : Int) * 7) * (5161514298160029807277463656866034657956510366727 : Int) = (757882140896393553706251117151081138311246080261 : Int) * 7 * 737359185451432829611066236695147808279501480961 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH4)) = N3.frac (757882140896393553706251117151081138311246080261) (5161514298160029807277463656866034657956510366727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5161514298160029807277463656866034657956510366727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5161514298160029807277463656866034657956510366727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (757882140896393553706251117151081138311246080261 : Int) * 5161514298160029807277463656866034657956510366727 = (757882140896393553706251117151081138311246080261 : Int) * 5161514298160029807277463656866034657956510366727 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH4)) = q11EdgeS000G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 3 2 q11EdgeS000G026082P04LogH4 q11EdgeS000G026082P04LogH3 q11EdgeS000G026082P04LogH4_exact hBridge32
theorem q11EdgeS000G026082P04LogH2_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 2 4 = q11EdgeS000G026082P04LogH2 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH2 = N3.frac (649341913804468190469794770955979196897858552987901543870615302929704416) (3165837699188473856948013942342326123003926091955185205942941113223155205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH3 = N3.frac (757882140896393553706251117151081138311246080261) (5161514298160029807277463656866034657956510366727) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5161514298160029807277463656866034657956510366727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (757882140896393553706251117151081138311246080261 : Int) * (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) = (3234874793354683816038396497502794459414666919372900536405416057014675 : Int) * 858696212552164940321281 * 5161514298160029807277463656866034657956510366727 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH3) = N3.frac (3234874793354683816038396497502794459414666919372900536405416057014675) (633167539837694771389602788468465224600785218391037041188588222644631041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3165837699188473856948013942342326123003926091955185205942941113223155205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633167539837694771389602788468465224600785218391037041188588222644631041 + (3234874793354683816038396497502794459414666919372900536405416057014675 : Int) * 5) * (3165837699188473856948013942342326123003926091955185205942941113223155205 : Int) = (649341913804468190469794770955979196897858552987901543870615302929704416 : Int) * 5 * 633167539837694771389602788468465224600785218391037041188588222644631041 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH3)) = N3.frac (649341913804468190469794770955979196897858552987901543870615302929704416) (3165837699188473856948013942342326123003926091955185205942941113223155205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3165837699188473856948013942342326123003926091955185205942941113223155205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3165837699188473856948013942342326123003926091955185205942941113223155205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (649341913804468190469794770955979196897858552987901543870615302929704416 : Int) * 3165837699188473856948013942342326123003926091955185205942941113223155205 = (649341913804468190469794770955979196897858552987901543870615302929704416 : Int) * 3165837699188473856948013942342326123003926091955185205942941113223155205 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH3)) = q11EdgeS000G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 2 3 q11EdgeS000G026082P04LogH3 q11EdgeS000G026082P04LogH2 q11EdgeS000G026082P04LogH3_exact hBridge32
theorem q11EdgeS000G026082P04LogH1_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 1 5 = q11EdgeS000G026082P04LogH1 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH1 = N3.frac (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081) (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH2 = N3.frac (649341913804468190469794770955979196897858552987901543870615302929704416) (3165837699188473856948013942342326123003926091955185205942941113223155205) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3165837699188473856948013942342326123003926091955185205942941113223155205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (649341913804468190469794770955979196897858552987901543870615302929704416 : Int) * (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) = (3880228265374426059494744845874883088361147009597439500177381025839741433368683466885552231520 : Int) * 858696212552164940321281 * 3165837699188473856948013942342326123003926091955185205942941113223155205 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH2) = N3.frac (3880228265374426059494744845874883088361147009597439500177381025839741433368683466885552231520) (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 + (3880228265374426059494744845874883088361147009597439500177381025839741433368683466885552231520 : Int) * 3) * (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 : Int) = (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081 : Int) * 3 * 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH2)) = N3.frac (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081) (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081 : Int) * 1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 = (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081 : Int) * 1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH2)) = q11EdgeS000G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 1 4 q11EdgeS000G026082P04LogH2 q11EdgeS000G026082P04LogH1 q11EdgeS000G026082P04LogH2_exact hBridge32
theorem q11EdgeS000G026082P04LogH0_exact : hsum (q11EdgeS000G026082P04LogY ^ 2) 0 6 = q11EdgeS000G026082P04LogH0 := by
  have hBridge1 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt2 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge6 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge8 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P04LogH0 = N3.frac (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P04LogH1 = N3.frac (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081) (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563) := rfl
  have hInt19 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29878159586529110004225 : Int) * (555339253165723790030795168729381173248852686402484630411599567625841637615812895236048902178081 : Int) * (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) = (5530838276916462219441892788314208195319882372065861305409607329967024865654785161025817306433987475412739016537464075 : Int) * 858696212552164940321281 * 1631095705108801535556932802575269571951307736121076935733202273644967239947120534506176736450563 := rfl
  have hBridge23 : ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH1) = N3.frac (5530838276916462219441892788314208195319882372065861305409607329967024865654785161025817306433987475412739016537464075) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 + (5530838276916462219441892788314208195319882372065861305409607329967024865654785161025817306433987475412739016537464075 : Int) * 1) * (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) = (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476 : Int) * 1 * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH1)) = N3.frac (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 = (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P04LogY ^ 2) * q11EdgeS000G026082P04LogH1)) = q11EdgeS000G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 0 5 q11EdgeS000G026082P04LogH1 q11EdgeS000G026082P04LogH0 q11EdgeS000G026082P04LogH1_exact hBridge32
theorem q11EdgeS000G026082P04LogP0_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P04LogP0 := by
  have hBridge1 : q11EdgeS000G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P04LogP1_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P04LogP1 := by
  have hBridge1 : q11EdgeS000G026082P04LogP1 = N3.frac (29878159586529110004225) (858696212552164940321281) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29878159586529110004225 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 1 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP0 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29878159586529110004225 : Int) * 858696212552164940321281 = (29878159586529110004225 : Int) * 858696212552164940321281 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP0 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 0 q11EdgeS000G026082P04LogP0 q11EdgeS000G026082P04LogP1 q11EdgeS000G026082P04LogP0_exact hBridge19
theorem q11EdgeS000G026082P04LogP2_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P04LogP2 := by
  have hBridge1 : q11EdgeS000G026082P04LogP2 = N3.frac (892704420278101357685847325898270979517850625) (737359185451432829611066236695147808279501480961) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP1 = N3.frac (29878159586529110004225) (858696212552164940321281) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29878159586529110004225 : Int) * (29878159586529110004225 : Int) * (737359185451432829611066236695147808279501480961 : Int) = (892704420278101357685847325898270979517850625 : Int) * 858696212552164940321281 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP1 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (892704420278101357685847325898270979517850625) (737359185451432829611066236695147808279501480961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (892704420278101357685847325898270979517850625 : Int) * 737359185451432829611066236695147808279501480961 = (892704420278101357685847325898270979517850625 : Int) * 737359185451432829611066236695147808279501480961 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP1 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 1 q11EdgeS000G026082P04LogP1 q11EdgeS000G026082P04LogP2 q11EdgeS000G026082P04LogP1_exact hBridge19
theorem q11EdgeS000G026082P04LogP3_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P04LogP3 := by
  have hBridge1 : q11EdgeS000G026082P04LogP3 = N3.frac (26672365132669065705606036441860028042335617419352726082656668890625) (633167539837694771389602788468465224600785218391037041188588222644631041) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP2 = N3.frac (892704420278101357685847325898270979517850625) (737359185451432829611066236695147808279501480961) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (737359185451432829611066236695147808279501480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (892704420278101357685847325898270979517850625 : Int) * (29878159586529110004225 : Int) * (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) = (26672365132669065705606036441860028042335617419352726082656668890625 : Int) * 737359185451432829611066236695147808279501480961 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP2 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (26672365132669065705606036441860028042335617419352726082656668890625) (633167539837694771389602788468465224600785218391037041188588222644631041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26672365132669065705606036441860028042335617419352726082656668890625 : Int) * 633167539837694771389602788468465224600785218391037041188588222644631041 = (26672365132669065705606036441860028042335617419352726082656668890625 : Int) * 633167539837694771389602788468465224600785218391037041188588222644631041 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP2 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 2 q11EdgeS000G026082P04LogP2 q11EdgeS000G026082P04LogP3 q11EdgeS000G026082P04LogP2_exact hBridge19
theorem q11EdgeS000G026082P04LogP4_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P04LogP4 := by
  have hBridge1 : q11EdgeS000G026082P04LogP4 = N3.frac (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625) (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP3 = N3.frac (26672365132669065705606036441860028042335617419352726082656668890625) (633167539837694771389602788468465224600785218391037041188588222644631041) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (633167539837694771389602788468465224600785218391037041188588222644631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26672365132669065705606036441860028042335617419352726082656668890625 : Int) * (29878159586529110004225 : Int) * (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) = (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625 : Int) * 633167539837694771389602788468465224600785218391037041188588222644631041 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP3 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625) (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625 : Int) * 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 = (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625 : Int) * 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP3 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 3 q11EdgeS000G026082P04LogP3 q11EdgeS000G026082P04LogP4 q11EdgeS000G026082P04LogP3_exact hBridge19
theorem q11EdgeS000G026082P04LogP5_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P04LogP5 := by
  have hBridge1 : q11EdgeS000G026082P04LogP5 = N3.frac (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP4 = N3.frac (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625) (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796921181984061022505654123695845541071276804831601051733382284455615067057193019812890625 : Int) * (29878159586529110004225 : Int) * (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) = (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625 : Int) * 543698568369600511852310934191756523983769245373692311911067424548322413315706844835392245483521 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP4 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 = (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP4 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 4 q11EdgeS000G026082P04LogP4 q11EdgeS000G026082P04LogP5 q11EdgeS000G026082P04LogP4_exact hBridge19
theorem q11EdgeS000G026082P04LogP6_exact : (q11EdgeS000G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P04LogP6 := by
  have hBridge1 : q11EdgeS000G026082P04LogP6 = N3.frac (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625) (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681) := rfl
  have hBridge2 : q11EdgeS000G026082P04LogP5 = N3.frac (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := rfl
  have hBridge3 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hInt4 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge8 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge10 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge9.trans hBridge8
  have hInt11 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23810538253205182308752850016604081674809223282389922760806030751406278451422755075130411010743120317303212890625 : Int) * (29878159586529110004225 : Int) * (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 : Int) = (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625 : Int) * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 * 858696212552164940321281 := rfl
  have hBridge15 : (q11EdgeS000G026082P04LogP5 * (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625) (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625 : Int) * 400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 = (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625 : Int) * 400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 := rfl
  have hBridge19 : (q11EdgeS000G026082P04LogP5 * (q11EdgeS000G026082P04LogY ^ 2)) = q11EdgeS000G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04LogY ^ 2) 5 q11EdgeS000G026082P04LogP5 q11EdgeS000G026082P04LogP6 q11EdgeS000G026082P04LogP5_exact hBridge19
def q11EdgeS000G026082P04LogPositive : QI := ⟨((554597800251 : Rat) / 549755813888), ((1109195602013 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P04LogPositive_exact : logPos q11EdgeS000G026082P04LogArgument q11EdgeS000G026082P04LogK = q11EdgeS000G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P04LogArgument q11EdgeS000G026082P04LogK q11EdgeS000G026082P04LogDown q11EdgeS000G026082P04LogUp q11EdgeS000G026082P04LogY q11EdgeS000G026082P04LogH0 q11EdgeS000G026082P04LogP6 q11EdgeS000G026082P04LogPositive
    q11EdgeS000G026082P04LogDown_exact q11EdgeS000G026082P04LogUp_exact q11EdgeS000G026082P04LogY_exact q11EdgeS000G026082P04LogH0_exact q11EdgeS000G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04LogDown = N3.frac (376902813953) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P04LogUp = N3.frac (753805627907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P04LogY = N3.frac (-172852999935) (926658627841) := rfl
  have hBridge7 : q11EdgeS000G026082P04LogH0 = N3.frac (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476) (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401) := rfl
  have hBridge8 : q11EdgeS000G026082P04LogP6 = N3.frac (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625) (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376902813953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376902813952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926658627841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926658627840 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172852999935 : Int) * 1 < (0 : Int) * 926658627841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172852999934 rfl
  have hBridge16 : q11EdgeS000G026082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P04LogY) = N3.frac (172852999935) (926658627841) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172852999935) (926658627841))
  have hInt18 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172852999935 : Int) * (472402739705926725256848779620210994854227181664722208124605145573948361609329238599080946345914858517298038991468574476 : Int) * (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) = (-81656230735682374159936844961997160418224016366767461032755429699794361686950743374960538309790159526806052130167944969454570659060 : Int) * 926658627841 * 466871901429010263037406886831896786658907299292656346819195538243981336743674453438055129039480871041885299974931110401 := rfl
  have hBridge22 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0) = N3.frac (-81656230735682374159936844961997160418224016366767461032755429699794361686950743374960538309790159526806052130167944969454570659060) (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-81656230735682374159936844961997160418224016366767461032755429699794361686950743374960538309790159526806052130167944969454570659060 : Int) * (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) = (-163312461471364748319873689923994320836448032733534922065510859399588723373901486749921076619580319053612104260335889938909141318120 : Int) * 1 * 432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) = N3.frac (-163312461471364748319873689923994320836448032733534922065510859399588723373901486749921076619580319053612104260335889938909141318120) (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371498494272828275039030407492093740930535825332721847865738201280518468715380082656775748454056837641448737629648385167848914562018067344033201074831422721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172852999935 : Int) * (711415061770420507018894495559595617785694306311063408932590593181807784089244080802661660335817901254304630808104099594414668212890625 : Int) * (371498494272828275039030407492093740930535825332721847865738201280518468715380082656775748454056837641448737629648385167848914562018067344033201074831422721 : Int) = (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 926658627841 * 400901133504118795369577345537710289221018035261701265325453487783492124645663290015183683765874398527936403129880827339040290151947383020743681 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) = N3.frac (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375) (371498494272828275039030407492093740930535825332721847865738201280518468715380082656775748454056837641448737629648385167848914562018067344033201074831422721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926658627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172852999935 : Int) * (-172852999935 : Int) * (858696212552164940321281 : Int) = (29878159586529110004225 : Int) * 926658627841 * 926658627841 := rfl
  have hBridge37 : (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) = N3.frac (29878159586529110004225) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P04LogY ^ 2) = (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogY) := pow_two q11EdgeS000G026082P04LogY
  have hBridge39 : (q11EdgeS000G026082P04LogY ^ 2) = N3.frac (29878159586529110004225) (858696212552164940321281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858696212552164940321281 - (29878159586529110004225 : Int) * 1) * (858696212552164940321281 : Int) = (828818052965635830317056 : Int) * 1 * 858696212552164940321281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2)) = N3.frac (828818052965635830317056) (858696212552164940321281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371498494272828275039030407492093740930535825332721847865738201280518468715380082656775748454056837641448737629648385167848914562018067344033201074831422721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858696212552164940321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358572279930914500037562691605837255540072816730547085757340787571305472063474562975470890171341440050360093046421734957269774032499555650866262888987754496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828818052965635830317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 858696212552164940321281 * (358572279930914500037562691605837255540072816730547085757340787571305472063474562975470890171341440050360093046421734957269774032499555650866262888987754496 : Int) = (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 371498494272828275039030407492093740930535825332721847865738201280518468715380082656775748454056837641448737629648385167848914562018067344033201074831422721 * (828818052965635830317056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))) = N3.frac (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375) (358572279930914500037562691605837255540072816730547085757340787571305472063474562975470890171341440050360093046421734957269774032499555650866262888987754496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358572279930914500037562691605837255540072816730547085757340787571305472063474562975470890171341440050360093046421734957269774032499555650866262888987754496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) = (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 1 * 358572279930914500037562691605837255540072816730547085757340787571305472063474562975470890171341440050360093046421734957269774032499555650866262888987754496 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2)))) = N3.frac (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375) (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G026082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G026082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753805627907 : Int) * 549755813888 - (376902813953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753805627906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376902813953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753805627906 : Int) = (1 : Int) * 1099511627776 * (376902813953 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) / q11EdgeS000G026082P04LogDown) = N3.frac (1) (753805627906) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-163312461471364748319873689923994320836448032733534922065510859399588723373901486749921076619580319053612104260335889938909141318120 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 - (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241) * (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) = (-67678158293831202034946267049521816666210956428823094226687892334751738546967466086144182458988138789143263926866999566638964924961174467976268243966036735 : Int) * 432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) = N3.frac (-67678158293831202034946267049521816666210956428823094226687892334751738546967466086144182458988138789143263926866999566638964924961174467976268243966036735) (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-67678158293831202034946267049521816666210956428823094226687892334751738546967466086144182458988138789143263926866999566638964924961174467976268243966036735 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) * (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Int) = (86243251117340872154939301403798507701919452733681015458168011245422134117187413571950620586765192497811841653705155121253742203819994820043745964772128460834233185380341 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogK : Rat) * L2.lo)) = N3.frac (86243251117340872154939301403798507701919452733681015458168011245422134117187413571950620586765192497811841653705155121253742203819994820043745964772128460834233185380341) (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-163312461471364748319873689923994320836448032733534922065510859399588723373901486749921076619580319053612104260335889938909141318120 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 + (122970227625960516884659637284734639109736902772716113514005960222636632346360601133181610721854123763682154767543416924666592170965829769287109375 : Int) * 432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241) * (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) = (-67678158047890746783025233280202542096741678209349288681255665306739818101694201393422980192624917345435016399502690031552131075627990126044608705391817985 : Int) * 432630875555725257416949946606449047956680152862952040231435542388637184183706324159313810767437536274640904112478334462693143274241 * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) = N3.frac (-67678158047890746783025233280202542096741678209349288681255665306739818101694201393422980192624917345435016399502690031552131075627990126044608705391817985) (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753805627906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67678158047890746783025233280202542096741678209349288681255665306739818101694201393422980192624917345435016399502690031552131075627990126044608705391817985 : Int) * 753805627906 + (1 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) * (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) = (-67678158047652905443921017497013168470278491669360261240451996854540075135205725434628926161478341024020964958859823297816839382568685577891481351251358977 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 * 753805627906 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) / q11EdgeS000G026082P04LogDown)) = N3.frac (-67678158047652905443921017497013168470278491669360261240451996854540075135205725434628926161478341024020964958859823297816839382568685577891481351251358977) (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67678158047652905443921017497013168470278491669360261240451996854540075135205725434628926161478341024020964958859823297816839382568685577891481351251358977 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248) * (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Int) = (86243251234727831512860816788682179794342904849249496065093960483694901421378564923443770234274420406946596720661922064647681048233232689803332616930473356030607250249739 : Int) * 179286139965457250018781345802918627770036408365273542878670393785652736031737281487735445085670720025180046523210867478634887016249777825433131444493877248 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) / q11EdgeS000G026082P04LogDown)) + ((q11EdgeS000G026082P04LogK : Rat) * L2.hi)) = N3.frac (86243251234727831512860816788682179794342904849249496065093960483694901421378564923443770234274420406946596720661922064647681048233232689803332616930473356030607250249739) (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109195600502 : Int) * 85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 ≤ (86243251117340872154939301403798507701919452733681015458168011245422134117187413571950620586765192497811841653705155121253742203819994820043745964772128460834233185380341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52725754466444982101614948545994639619365031135219200092853830446985056572027942725077807373427148593911764547916725732919773784724681823141442300377192562296298579951616 rfl
  have hInt115 : (86243251117340872154939301403798507701919452733681015458168011245422134117187413571950620586765192497811841653705155121253742203819994820043745964772128460834233185380341 : Int) * 1099511627776 < ((1109195600502 : Int)+1) * 85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32764539019891368348319698920149267817976853651993907435198687341736378989980572388626609419285406349735642279633622300334318916352673478445248337446807437703701420048383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogK : Rat) * L2.lo))) = N3.frac (1109195600502) 1099511627776 := root129_rdn_cert (1109195600502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109195602013 : Int)-1) * 85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 < (86243251234727831512860816788682179794342904849249496065093960483694901421378564923443770234274420406946596720661922064647681048233232689803332616930473356030607250249739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30709353401996983586370721413428161499009986163665699200789626800901527474985418077440252731192747091026147496228944352235368939967982122782678605522563799837910409150463 rfl
  have hInt119 : (86243251234727831512860816788682179794342904849249496065093960483694901421378564923443770234274420406946596720661922064647681048233232689803332616930473356030607250249739 : Int) * 1099511627776 ≤ (1109195602013 : Int) * 85490293486336350449934647466143907437341884787213107528052517788721435562008515113704416792712554943647406827550348033254092701077355301586690637824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54780940084339366863563926052715745938331898623547408327262890987819908087023097036264164061519807852621259331321403681018723761109373178804012032301436200162089590849536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) / q11EdgeS000G026082P04LogDown)) + ((q11EdgeS000G026082P04LogK : Rat) * L2.hi))) = N3.frac (1109195602013) 1099511627776 := root129_rup_cert (1109195602013 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P04LogPositive.lo = N3.frac (554597800251) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G026082P04LogPositive.hi = N3.frac (1109195602013) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109195600502 : Int) * 549755813888 = (554597800251 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogK : Rat) * L2.lo))) = q11EdgeS000G026082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109195602013 : Int) * 1099511627776 = (1109195602013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P04LogY * q11EdgeS000G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P04LogY) * q11EdgeS000G026082P04LogP6) / ((1 : Rat) - (q11EdgeS000G026082P04LogY ^ 2))))) + ((q11EdgeS000G026082P04LogUp - q11EdgeS000G026082P04LogDown) / q11EdgeS000G026082P04LogDown)) + ((q11EdgeS000G026082P04LogK : Rat) * L2.hi))) = q11EdgeS000G026082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P04LogValue : QI := ⟨((554597800251 : Rat) / 549755813888), ((1109195602013 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P04LogValue_exact : logI q11EdgeS000G026082P04LogArgument = q11EdgeS000G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P04LogArgument q11EdgeS000G026082P04LogK q11EdgeS000G026082P04LogPositive q11EdgeS000G026082P04LogValue q11EdgeS000G026082P04LogK_exact q11EdgeS000G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04LogArgument = N3.frac (109783831567722815586736565087946229955161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (109783831567722815586736565087946229955161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109783831567722815586736565087946229955160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P04LogPositive.lo = N3.frac (554597800251) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G026082P04LogPositive.hi = N3.frac (1109195602013) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P04LogValue.lo = N3.frac (554597800251) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G026082P04LogValue.hi = N3.frac (1109195602013) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554597800251 : Int) * 549755813888 = (554597800251 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G026082P04LogPositive.lo = q11EdgeS000G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109195602013 : Int) * 1099511627776 = (1109195602013 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P04LogPositive.hi = q11EdgeS000G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P04AtanMagnitude : Rat := ((331205602176389494619 : Rat) / 9310244610000000000)
def q11EdgeS000G026082P04AtanReduced : Rat := ((9310244610000000000 : Rat) / 331205602176389494619)
def q11EdgeS000G026082P04AtanRatio : Rat := ((9310244610000000000 : Rat) / 331205602176389494619)
def q11EdgeS000G026082P04AtanDown : Rat := ((15453727441 : Rat) / 549755813888)
def q11EdgeS000G026082P04AtanUp : Rat := ((30907454883 : Rat) / 1099511627776)
def q11EdgeS000G026082P04AtanIndex : Nat := 0
theorem q11EdgeS000G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P04AtanArgument = q11EdgeS000G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P04AtanArgument = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (331205602176389494619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331205602176389494619 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P04AtanMagnitude = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331205602176389494619 : Int) * 9310244610000000000 = (331205602176389494619 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P04AtanArgument = q11EdgeS000G026082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P04AtanMagnitude = q11EdgeS000G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P04AtanMagnitude = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (331205602176389494619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321895357566389494618 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (331205602176389494619 : Int) = (9310244610000000000 : Int) * 1 * (331205602176389494619 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P04AtanMagnitude) = N3.frac (9310244610000000000) (331205602176389494619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P04AtanReduced = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hInt14 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 331205602176389494619 = (9310244610000000000 : Int) * 331205602176389494619 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P04AtanMagnitude) = q11EdgeS000G026082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P04AtanIndex_exact : atIdx q11EdgeS000G026082P04AtanReduced = q11EdgeS000G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P04AtanReduced = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (331205602176389494619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331205602176389494618 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 331205602176389494619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256723645296389494618 rfl
  have hBridge13 : q11EdgeS000G026082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P04AtanIndex]
theorem q11EdgeS000G026082P04AtanRatio_exact : (q11EdgeS000G026082P04AtanReduced - (q11EdgeS000G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P04AtanReduced * ((q11EdgeS000G026082P04AtanIndex : Rat) / 4)) = q11EdgeS000G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P04AtanReduced = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 331205602176389494619) * (331205602176389494619 : Int) = (9310244610000000000 : Int) * 331205602176389494619 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P04AtanReduced - ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (331205602176389494619) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 331205602176389494619 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P04AtanReduced * ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P04AtanReduced * ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (331205602176389494619 : Int) = (9310244610000000000 : Int) * 331205602176389494619 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P04AtanReduced - ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P04AtanReduced * ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (331205602176389494619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P04AtanRatio = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hInt35 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (331205602176389494619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 331205602176389494619 = (9310244610000000000 : Int) * 331205602176389494619 := rfl
  have hBridge38 : ((q11EdgeS000G026082P04AtanReduced - ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P04AtanReduced * ((q11EdgeS000G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P04AtanDown_exact : rdn q11EdgeS000G026082P04AtanRatio = q11EdgeS000G026082P04AtanDown := by
  have hBridge1 : q11EdgeS000G026082P04AtanRatio = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hInt2 : 0 < (331205602176389494619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30907454882 : Int) * 331205602176389494619 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201430976764475720042 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((30907454882 : Int)+1) * 331205602176389494619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129774625411913774576 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P04AtanRatio) = N3.frac (30907454882) 1099511627776 := root129_rdn_cert (30907454882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907454882 : Int) * 549755813888 = (15453727441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P04AtanRatio) = q11EdgeS000G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P04AtanUp_exact : rup q11EdgeS000G026082P04AtanRatio = q11EdgeS000G026082P04AtanUp := by
  have hBridge1 : q11EdgeS000G026082P04AtanRatio = N3.frac (9310244610000000000) (331205602176389494619) := rfl
  have hInt2 : 0 < (331205602176389494619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30907454883 : Int)-1) * 331205602176389494619 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201430976764475720041 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (30907454883 : Int) * 331205602176389494619 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129774625411913774577 rfl
  have hBridge5 : (rup q11EdgeS000G026082P04AtanRatio) = N3.frac (30907454883) 1099511627776 := root129_rup_cert (30907454883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P04AtanUp = N3.frac (30907454883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907454883 : Int) * 1099511627776 = (30907454883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P04AtanRatio) = q11EdgeS000G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P04AtanH0 : Rat := ((8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G026082P04AtanH1 : Rat := ((9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G026082P04AtanH2 : Rat := ((19120849314077371003191817235424595417140174485202508553189807821596372517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G026082P04AtanH3 : Rat := ((9037487251298937635597164211279979512362939969279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G026082P04AtanH4 : Rat := ((3322396644713843782765655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P04AtanP1 : Rat := ((238817691820716408481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G026082P04AtanP2 : Rat := ((57033889926574676952065897891951648727361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G026082P04AtanP3 : Rat := ((13620701947821373191002349080939991743832468682677234277148641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G026082P04AtanP4 : Rat := ((3252864600156636409530601450935087299964434857106764668137461483091589810910024321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G026082P04AtanP5 : Rat := ((776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G026082P04AtanP6 : Rat := ((185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G026082P04AtanH6_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 6 0 = q11EdgeS000G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P04AtanH5_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 5 1 = q11EdgeS000G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238817691820716408481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH6)) = q11EdgeS000G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 5 0 q11EdgeS000G026082P04AtanH6 q11EdgeS000G026082P04AtanH5 q11EdgeS000G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1e27908b7dad8d7 : q11EdgeS000G026082P04AtanH4 = N3.frac (3322396644713843782765655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanH4_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 4 2 = q11EdgeS000G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH4 = N3.frac (3322396644713843782765655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1e27908b7dad8d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238817691820716408481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238817691820716408481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH5) = N3.frac (-238817691820716408481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238817691820716408481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322396644713843782765655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH5)) = N3.frac (3322396644713843782765655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322396644713843782765655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322396644713843782765655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH5)) = q11EdgeS000G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 4 1 q11EdgeS000G026082P04AtanH5 q11EdgeS000G026082P04AtanH4 q11EdgeS000G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92606d8897d3c56c : q11EdgeS000G026082P04AtanH3 = N3.frac (9037487251298937635597164211279979512362939969279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanH3_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 3 3 = q11EdgeS000G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH3 = N3.frac (9037487251298937635597164211279979512362939969279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92606d8897d3c56c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH4 = N3.frac (3322396644713843782765655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1e27908b7dad8d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-238817691820716408481 : Int) * (3322396644713843782765655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-793447098003452969733670164574524536877520055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH4) = N3.frac (-793447098003452969733670164574524536877520055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-793447098003452969733670164574524536877520055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037487251298937635597164211279979512362939969279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH4)) = N3.frac (9037487251298937635597164211279979512362939969279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037487251298937635597164211279979512362939969279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037487251298937635597164211279979512362939969279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH4)) = q11EdgeS000G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 3 2 q11EdgeS000G026082P04AtanH4 q11EdgeS000G026082P04AtanH3 q11EdgeS000G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdf4621e12511169 : q11EdgeS000G026082P04AtanH2 = N3.frac (19120849314077371003191817235424595417140174485202508553189807821596372517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanH2_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 2 4 = q11EdgeS000G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH2 = N3.frac (19120849314077371003191817235424595417140174485202508553189807821596372517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fdf4621e12511169
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH3 = N3.frac (9037487251298937635597164211279979512362939969279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92606d8897d3c56c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-238817691820716408481 : Int) * (9037487251298937635597164211279979512362939969279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2158311845214363115465202961463827410859917130760595544141865355055199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH3) = N3.frac (-2158311845214363115465202961463827410859917130760595544141865355055199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2158311845214363115465202961463827410859917130760595544141865355055199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120849314077371003191817235424595417140174485202508553189807821596372517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH3)) = N3.frac (19120849314077371003191817235424595417140174485202508553189807821596372517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120849314077371003191817235424595417140174485202508553189807821596372517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120849314077371003191817235424595417140174485202508553189807821596372517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH3)) = q11EdgeS000G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 2 3 q11EdgeS000G026082P04AtanH3 q11EdgeS000G026082P04AtanH2 q11EdgeS000G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b181cf4f63947ef8 : q11EdgeS000G026082P04AtanH1 = N3.frac (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanH1_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 1 5 = q11EdgeS000G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH1 = N3.frac (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b181cf4f63947ef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH2 = N3.frac (19120849314077371003191817235424595417140174485202508553189807821596372517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fdf4621e12511169
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238817691820716408481 : Int) * (19120849314077371003191817235424595417140174485202508553189807821596372517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4566397098839686314488595706152265511116026689740952791713616488433008250120975487170014116677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH2) = N3.frac (-4566397098839686314488595706152265511116026689740952791713616488433008250120975487170014116677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4566397098839686314488595706152265511116026689740952791713616488433008250120975487170014116677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH2)) = N3.frac (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH2)) = q11EdgeS000G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 1 4 q11EdgeS000G026082P04AtanH2 q11EdgeS000G026082P04AtanH1 q11EdgeS000G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a6e5eb6c3b9ba26 : q11EdgeS000G026082P04AtanH0 = N3.frac (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanH0_exact : hsum (-q11EdgeS000G026082P04AtanDown ^ 2) 0 6 = q11EdgeS000G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge8 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (-238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P04AtanH0 = N3.frac (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2a6e5eb6c3b9ba26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P04AtanH1 = N3.frac (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b181cf4f63947ef8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238817691820716408481 : Int) * (9632406362622453849491175742676006689044054767536563536617790512553222395174253381061740964054203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2300389054200677088050577359662664763409096206703992661887928457351483646497321564644777846541201905840993007172895643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH1) = N3.frac (-2300389054200677088050577359662664763409096206703992661887928457351483646497321564644777846541201905840993007172895643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2300389054200677088050577359662664763409096206703992661887928457351483646497321564644777846541201905840993007172895643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH1)) = N3.frac (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P04AtanDown ^ 2)) * q11EdgeS000G026082P04AtanH1)) = q11EdgeS000G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P04AtanDown ^ 2) 0 5 q11EdgeS000G026082P04AtanH1 q11EdgeS000G026082P04AtanH0 q11EdgeS000G026082P04AtanH1_exact hBridge33
theorem q11EdgeS000G026082P04AtanP0_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f25286c6a090ad4 : q11EdgeS000G026082P04AtanP1 = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP1_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP1 = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f25286c6a090ad4
  have hBridge2 : q11EdgeS000G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP0 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238817691820716408481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238817691820716408481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP0 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 0 q11EdgeS000G026082P04AtanP0 q11EdgeS000G026082P04AtanP1 q11EdgeS000G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d501a1937769b60a : q11EdgeS000G026082P04AtanP2 = N3.frac (57033889926574676952065897891951648727361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP2_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP2 = N3.frac (57033889926574676952065897891951648727361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d501a1937769b60a
  have hBridge2 : q11EdgeS000G026082P04AtanP1 = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f25286c6a090ad4
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238817691820716408481 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57033889926574676952065897891951648727361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP1 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (57033889926574676952065897891951648727361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57033889926574676952065897891951648727361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57033889926574676952065897891951648727361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP1 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 1 q11EdgeS000G026082P04AtanP1 q11EdgeS000G026082P04AtanP2 q11EdgeS000G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5c09b8ae1611990 : q11EdgeS000G026082P04AtanP3 = N3.frac (13620701947821373191002349080939991743832468682677234277148641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP3_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP3 = N3.frac (13620701947821373191002349080939991743832468682677234277148641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5c09b8ae1611990
  have hBridge2 : q11EdgeS000G026082P04AtanP2 = N3.frac (57033889926574676952065897891951648727361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d501a1937769b60a
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57033889926574676952065897891951648727361 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13620701947821373191002349080939991743832468682677234277148641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP2 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (13620701947821373191002349080939991743832468682677234277148641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13620701947821373191002349080939991743832468682677234277148641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13620701947821373191002349080939991743832468682677234277148641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP2 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 2 q11EdgeS000G026082P04AtanP2 q11EdgeS000G026082P04AtanP3 q11EdgeS000G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60ea1b3d18d5def5 : q11EdgeS000G026082P04AtanP4 = N3.frac (3252864600156636409530601450935087299964434857106764668137461483091589810910024321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP4_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP4 = N3.frac (3252864600156636409530601450935087299964434857106764668137461483091589810910024321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60ea1b3d18d5def5
  have hBridge2 : q11EdgeS000G026082P04AtanP3 = N3.frac (13620701947821373191002349080939991743832468682677234277148641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5c09b8ae1611990
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13620701947821373191002349080939991743832468682677234277148641 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3252864600156636409530601450935087299964434857106764668137461483091589810910024321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP3 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (3252864600156636409530601450935087299964434857106764668137461483091589810910024321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3252864600156636409530601450935087299964434857106764668137461483091589810910024321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3252864600156636409530601450935087299964434857106764668137461483091589810910024321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP3 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 3 q11EdgeS000G026082P04AtanP3 q11EdgeS000G026082P04AtanP4 q11EdgeS000G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e7617680e6a5f8d : q11EdgeS000G026082P04AtanP5 = N3.frac (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP5_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP5 = N3.frac (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e7617680e6a5f8d
  have hBridge2 : q11EdgeS000G026082P04AtanP4 = N3.frac (3252864600156636409530601450935087299964434857106764668137461483091589810910024321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60ea1b3d18d5def5
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3252864600156636409530601450935087299964434857106764668137461483091589810910024321 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP4 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP4 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 4 q11EdgeS000G026082P04AtanP4 q11EdgeS000G026082P04AtanP5 q11EdgeS000G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92384e5d5197149a : q11EdgeS000G026082P04AtanP6 = N3.frac (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanP6_exact : (q11EdgeS000G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P04AtanP6 = N3.frac (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92384e5d5197149a
  have hBridge2 : q11EdgeS000G026082P04AtanP5 = N3.frac (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e7617680e6a5f8d
  have hBridge3 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453727441 : Int) * (15453727441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238817691820716408481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P04AtanDown ^ 2) = (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanDown) := pow_two q11EdgeS000G026082P04AtanDown
  have hBridge10 : (q11EdgeS000G026082P04AtanDown ^ 2) = N3.frac (238817691820716408481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776841615614725497566167376420881641736183102587158973482520159196812264176059915081591881971480666401 : Int) * (238817691820716408481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P04AtanP5 * (q11EdgeS000G026082P04AtanDown ^ 2)) = N3.frac (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P04AtanP5 * (q11EdgeS000G026082P04AtanDown ^ 2)) = q11EdgeS000G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P04AtanDown ^ 2) 5 q11EdgeS000G026082P04AtanP5 q11EdgeS000G026082P04AtanP6 q11EdgeS000G026082P04AtanP5_exact hBridge19
def q11EdgeS000G026082P04AtanSeries : QI := ⟨((530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Rat) / (45045 * 2 ^ 507)), ((530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G026082P04AtanShifted : QI := ⟨((530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Rat) / (45045 * 2 ^ 507)), ((530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G026082P04AtanPositive : QI := ⟨((555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Rat) / (859165191650390625 * 2 ^ 507)), ((555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G026082P04AtanValue : QI := ⟨((848104754135 : Rat) / 549755813888), ((106013094267 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_c7d6920f273f0e74 : q11EdgeS000G026082P04AtanSeries.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a90a617ba407e817 : q11EdgeS000G026082P04AtanSeries.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanSeries_exact : atser q11EdgeS000G026082P04AtanRatio = q11EdgeS000G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P04AtanRatio q11EdgeS000G026082P04AtanDown q11EdgeS000G026082P04AtanUp q11EdgeS000G026082P04AtanH0 q11EdgeS000G026082P04AtanP6 q11EdgeS000G026082P04AtanSeries
    q11EdgeS000G026082P04AtanDown_exact q11EdgeS000G026082P04AtanUp_exact q11EdgeS000G026082P04AtanH0_exact q11EdgeS000G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04AtanDown = N3.frac (15453727441) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P04AtanUp = N3.frac (30907454883) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P04AtanH0 = N3.frac (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2a6e5eb6c3b9ba26
  have hBridge7 : q11EdgeS000G026082P04AtanP6 = N3.frac (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92384e5d5197149a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15453727441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15453727441 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15453727441 : Int) * (8735488505058239033026949355248185132651073884411713460422325616868179776400724103622582906836737690599436830123266620517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (134995858421158575847825872543716135949898125565651758445157560834433042290285114292422436974680439756135484680821980786042896506997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) = N3.frac (134995858421158575847825872543716135949898125565651758445157560834433042290285114292422436974680439756135484680821980786042896506997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15453727441 : Int) * (185523521551384949653473251935563393695980864970388581557758385266299781579696769476031522024007476048867366289357208146881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) = N3.frac (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat)) = N3.frac (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134995858421158575847825872543716135949898125565651758445157560834433042290285114292422436974680439756135484680821980786042896506997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) - ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat))) = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134995858421158575847825872543716135949898125565651758445157560834433042290285114292422436974680439756135484680821980786042896506997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2867029935949592488014283034396122380954665904403809675252197284837667027130466294910799523683400193405531875395237833790603668261521 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530399931055733606688962967281099021215079162987312680721730563308933729225635939063512753925081850366118200877400456465548977437002726089339151106686289049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) + ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat))) = N3.frac (530399931055733606688962967281099021215079162987312680721730563308933729225635939063512753925081850366118200877400456465548977437002726089339151106686289049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30907454883 : Int) * 549755813888 - (15453727441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G026082P04AtanUp - q11EdgeS000G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((530399931055733606688962967281099021215079162987312680721730563308933729225635939063512753925081850366118200877400456465548977437002726089339151106686289049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) + ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P04AtanUp - q11EdgeS000G026082P04AtanDown)) = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P04AtanSeries.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7d6920f273f0e74
  have hBridge52 : q11EdgeS000G026082P04AtanSeries.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a90a617ba407e817
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) - ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat))) = q11EdgeS000G026082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanH0) + ((q11EdgeS000G026082P04AtanDown * q11EdgeS000G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P04AtanUp - q11EdgeS000G026082P04AtanDown)) = q11EdgeS000G026082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_932030eae32dbaf1 : q11EdgeS000G026082P04AtanShifted.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02de50375b22856a : q11EdgeS000G026082P04AtanShifted.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanShifted_exact : atanS q11EdgeS000G026082P04AtanReduced = q11EdgeS000G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P04AtanReduced q11EdgeS000G026082P04AtanRatio q11EdgeS000G026082P04AtanIndex q11EdgeS000G026082P04AtanSeries q11EdgeS000G026082P04AtanShifted
    q11EdgeS000G026082P04AtanIndex_exact q11EdgeS000G026082P04AtanRatio_exact q11EdgeS000G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04AtanSeries.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7d6920f273f0e74
  have hBridge5 : q11EdgeS000G026082P04AtanSeries.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a90a617ba407e817
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P04AtanSeries.lo) = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P04AtanSeries.hi) = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P04AtanShifted.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_932030eae32dbaf1
  have hBridge17 : q11EdgeS000G026082P04AtanShifted.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02de50375b22856a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P04AtanSeries.lo) = q11EdgeS000G026082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P04AtanSeries.hi) = q11EdgeS000G026082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1c10ae1ebf483e21 : q11EdgeS000G026082P04AtanPositive.lo = N3.frac (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9178b3ca50027e35 : q11EdgeS000G026082P04AtanPositive.hi = N3.frac (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P04AtanPositive_exact : atanP q11EdgeS000G026082P04AtanMagnitude = q11EdgeS000G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P04AtanMagnitude q11EdgeS000G026082P04AtanReduced q11EdgeS000G026082P04AtanShifted q11EdgeS000G026082P04AtanPositive
    q11EdgeS000G026082P04AtanReduced_exact q11EdgeS000G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04AtanMagnitude = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (331205602176389494619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321895357566389494618 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P04AtanShifted.lo = N3.frac (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_932030eae32dbaf1
  have hBridge24 : q11EdgeS000G026082P04AtanShifted.hi = N3.frac (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02de50375b22856a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530399931072899031914669006107098050416255087821595591285249072279936015022306455417899514466868860670377843924384636655046506896026829368693831381542470809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P04AtanShifted.hi) = N3.frac (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530399931055733606669094449824968345273140181558947552621714728591415328176138211879587721427067718942386360178274493125248641540513727901170267685633948519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P04AtanShifted.lo) = N3.frac (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P04AtanPositive.lo = N3.frac (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c10ae1ebf483e21
  have hBridge46 : q11EdgeS000G026082P04AtanPositive.hi = N3.frac (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9178b3ca50027e35
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P04AtanShifted.hi) = q11EdgeS000G026082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P04AtanShifted.lo) = q11EdgeS000G026082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P04AtanValue_exact : atanI q11EdgeS000G026082P04AtanArgument = q11EdgeS000G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P04AtanArgument q11EdgeS000G026082P04AtanMagnitude q11EdgeS000G026082P04AtanPositive q11EdgeS000G026082P04AtanValue
    q11EdgeS000G026082P04AtanMagnitude_exact q11EdgeS000G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04AtanArgument = N3.frac (331205602176389494619) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (331205602176389494619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331205602176389494619 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P04AtanPositive.lo = N3.frac (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c10ae1ebf483e21
  have hBridge10 : q11EdgeS000G026082P04AtanPositive.hi = N3.frac (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9178b3ca50027e35
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696209508270 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340643709366082988652638618924811791916632900920754582732400359432551219872820118470047408624662377265888485576457350609026800744430067289769954396826705742201263275114496 rfl
  have hInt13 : (555346631648188343781485192061626662720745447426057251030180212132663992735559685896322557422427882179881448618943544849205911424492459349678020415326779512303556389944971 : Int) * 1099511627776 < ((1696209508270 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19341349063315718707576541948233139264027843620285098523153497198040447263528917967249713711324812086801188951193878391486361660622197187981958506648494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P04AtanPositive.lo) = N3.frac (1696209508270) 1099511627776 := root129_rdn_cert (1696209508270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696209508272 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 340643711761794787697965425567406197286797439992969624635245087273624877186729489258144194014391622811432019032127449887390989629383393008499846679971647210190240871350271 rfl
  have hInt17 : (555346631648515748287023035373681220518851662891498983991891284556703585345904079697647051117297728972785545233471345777235340810533904228115712793207229629591302770868597 : Int) * 1099511627776 ≤ (1696209508272 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19341346667603919662249735305638733893863304548070056620308769356966789949619547179152928321595566541257655495523779113122172775668871469252066223503552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G026082P04AtanPositive.hi) = N3.frac (1696209508272) 1099511627776 := root129_rup_cert (1696209508272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P04AtanValue.lo = N3.frac (848104754135) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G026082P04AtanValue.hi = N3.frac (106013094267) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696209508270 : Int) * 549755813888 = (848104754135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P04AtanPositive.lo) = q11EdgeS000G026082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696209508272 : Int) * 68719476736 = (106013094267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P04AtanPositive.hi) = q11EdgeS000G026082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P04 : EV := ⟨⟨((-411545904497 : Rat) / 549755813888), ((-823091807743 : Rat) / 1099511627776)⟩, ⟨((554597800251 : Rat) / 1099511627776), ((1109195602013 : Rat) / 2199023255552)⟩, ⟨((848104754135 : Rat) / 549755813888), ((106013094267 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G026082P04AtU_exact : edge q11EdgeS000G026082P04U q11EdgeS000G026082Y = q11EdgeS000G026082P04 := by
  refine q11Edge082_exact q11EdgeS000G026082P04U q11EdgeS000G026082Y q11EdgeS000G026082P04LogArgument q11EdgeS000G026082P04AtanArgument q11EdgeS000G026082P04LogValue q11EdgeS000G026082P04AtanValue q11EdgeS000G026082P04
    q11EdgeS000G026082P04LogArgument_exact q11EdgeS000G026082P04AtanArgument_exact q11EdgeS000G026082P04LogValue_exact q11EdgeS000G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P04U = N3.frac (331205602176389494619) (200082645882704405000) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (200082645882704405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200082645882704404999 rfl
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (331205602176389494619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331205602176389494619 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P04LogValue.lo = N3.frac (554597800251) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G026082P04LogValue.hi = N3.frac (1109195602013) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554597800251 : Int) * (1099511627776 : Int) = (554597800251 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) = N3.frac (554597800251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109195602013 : Int) * (2199023255552 : Int) = (1109195602013 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) = N3.frac (1109195602013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P04AtanValue.lo = N3.frac (848104754135) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G026082P04AtanValue.hi = N3.frac (106013094267) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554597800251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544913827525 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544913827525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (331205602176389494619 : Int) * (-544913827525 : Int) * (8799727826568852188263822131200 : Int) = (-7219140495186354787921587263519 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (-7219140495186354787921587263519) (8799727826568852188263822131200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (848104754135 : Int) * (171869684112672894302027776 : Int) = (12337597993594935878671875 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.lo) = N3.frac (12337597993594935878671875) (171869684112672894302027776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7219140495186354787921587263519 : Int) * 171869684112672894302027776 + (12337597993594935878671875 : Int) * 8799727826568852188263822131200) * (8799727826568852188263822131200 : Int) = (-6587455477914294070933587263519 : Int) * 8799727826568852188263822131200 * 171869684112672894302027776 := rfl
  have hBridge57 : ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.lo)) = N3.frac (-6587455477914294070933587263519) (8799727826568852188263822131200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109195602013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089827653539 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089827653539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (331205602176389494619 : Int) * (-1089827653539 : Int) * (439986391328442609413191106560000 : Int) = (-360957024258866074507554836806641 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (-360957024258866074507554836806641) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21483710514084111787753472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (106013094267 : Int) * (21483710514084111787753472 : Int) = (1542199749201185391984375 : Int) * 40016529176540881 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.hi) = N3.frac (1542199749201185391984375) (21483710514084111787753472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21483710514084111787753472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-360957024258866074507554836806641 : Int) * 21483710514084111787753472 + (1542199749201185391984375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-329372773395225797679714836806641 : Int) * 439986391328442609413191106560000 * 21483710514084111787753472 := rfl
  have hBridge77 : ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.hi)) = N3.frac (-329372773395225797679714836806641) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8799727826568852188263822131200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-823091808994 : Int) * 8799727826568852188263822131200 ≤ (-6587455477914294070933587263519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922952382130673991343256109056 rfl
  have hInt80 : (-6587455477914294070933587263519 : Int) * 1099511627776 < ((-823091808994 : Int)+1) * 8799727826568852188263822131200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6876775444438178196920566022143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.lo))) = N3.frac (-823091808994) 1099511627776 := root129_rdn_cert (-823091808994 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-823091807743 : Int)-1) * 439986391328442609413191106560000 < (-329372773395225797679714836806641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406530032168674825446093523779583 rfl
  have hInt84 : (-329372773395225797679714836806641 : Int) * 1099511627776 ≤ (-823091807743 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33456359159767783967097582780416 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.hi))) = N3.frac (-823091807743) 1099511627776 := root129_rup_cert (-823091807743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P04.g.lo = N3.frac (-411545904497) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-823091808994 : Int) * 549755813888 = (-411545904497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.lo))) = q11EdgeS000G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P04.g.hi = N3.frac (-823091807743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-823091807743 : Int) * 1099511627776 = (-823091807743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P04AtanValue.hi))) = q11EdgeS000G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P04.l.lo = N3.frac (554597800251) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554597800251 : Int) * 1099511627776 = (554597800251 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.lo) = q11EdgeS000G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P04.l.hi = N3.frac (1109195602013) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109195602013 : Int) * 2199023255552 = (1109195602013 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P04LogValue.hi) = q11EdgeS000G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P04.a.lo = N3.frac (848104754135) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848104754135 : Int) * 549755813888 = (848104754135 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G026082P04AtanValue.lo = q11EdgeS000G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P04.a.hi = N3.frac (106013094267) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106013094267 : Int) * 68719476736 = (106013094267 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G026082P04AtanValue.hi = q11EdgeS000G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P04_exact : edge (q11EdgeS000G026082X - pinnedEdge 4) q11EdgeS000G026082Y = q11EdgeS000G026082P04 := by
  rw [q11EdgeS000G026082P04U_exact]
  exact q11EdgeS000G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
