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
def q11EdgeS000G026082P02U : Rat := ((381226263647065595869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082P02LogArgument : Rat := ((145420144749000001528808100451304029865161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082P02AtanArgument : Rat := ((381226263647065595869 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082P02U_exact : q11EdgeS000G026082X - pinnedEdge 2 = q11EdgeS000G026082P02U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (16 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (381226263647065595869 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 2) = N3.frac (381226263647065595869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P02U = N3.frac (381226263647065595869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (381226263647065595869 : Int) * 200082645882704405000 = (381226263647065595869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 2) = q11EdgeS000G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P02LogArgument_exact : q11EdgeS000G026082P02U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P02LogArgument := by
  have hBridge1 : q11EdgeS000G026082P02U = N3.frac (381226263647065595869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (381226263647065595869 : Int) * (381226263647065595869 : Int) * (40033065183423689990269516606404025000000 : Int) = (145333464094301967476708100451304029865161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082P02U * q11EdgeS000G026082P02U) = N3.frac (145333464094301967476708100451304029865161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02U ^ 2) = (q11EdgeS000G026082P02U * q11EdgeS000G026082P02U) := pow_two q11EdgeS000G026082P02U
  have hBridge8 : (q11EdgeS000G026082P02U ^ 2) = N3.frac (145333464094301967476708100451304029865161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((145333464094301967476708100451304029865161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P02U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P02LogArgument = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 = (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P02U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P02AtanArgument_exact : q11EdgeS000G026082P02U / q11EdgeS000G026082Y = q11EdgeS000G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P02U = N3.frac (381226263647065595869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (381226263647065595869 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (381226263647065595869 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P02U / q11EdgeS000G026082Y) = N3.frac (381226263647065595869) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P02AtanArgument = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (381226263647065595869 : Int) * 9310244610000000000 = (381226263647065595869 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P02U / q11EdgeS000G026082Y) = q11EdgeS000G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P02LogK : Int := 2
def q11EdgeS000G026082P02LogDown : Rat := ((499247120261 : Rat) / 549755813888)
def q11EdgeS000G026082P02LogUp : Rat := ((998494240523 : Rat) / 1099511627776)
def q11EdgeS000G026082P02LogY : Rat := ((-50508693627 : Rat) / 1049002934149)
theorem q11EdgeS000G026082P02LogK_exact : logRed q11EdgeS000G026082P02LogArgument = q11EdgeS000G026082P02LogK := by
  have hBridge1 : q11EdgeS000G026082P02LogArgument = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17317738268911012263604287940154195375559 : Int) * 145420144749000001528808100451304029865161 + (62906699605732340245646688291003547683541 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P02LogArgument.num = (145420144749000001528808100451304029865161 : Int) ∧ q11EdgeS000G026082P02LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-17317738268911012263604287940154195375559) (62906699605732340245646688291003547683541) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145420144749000001528808100451304029865161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145420144749000001528808100451304029865161 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145420144749000001528808100451304029865161 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (145420144749000001528808100451304029865161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P02LogArgument / pow2z (2 : Int)) = N3.frac (145420144749000001528808100451304029865161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (145420144749000001528808100451304029865161 : Int) * 3 ≤ (4 : Int) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204268608687779035257887964348552310404517 rfl
  have hBridge42 : (q11EdgeS000G026082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160132260733694759961078066425616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160132260733694759961078066425616099999999 rfl
  have hInt45 : (2 : Int) * 160132260733694759961078066425616100000000 ≤ (145420144749000001528808100451304029865161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115995912779610484664268168502679889595483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145420144749000001528808100451304029865161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G026082P02LogDown_exact : rdn (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK) = q11EdgeS000G026082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogArgument = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145420144749000001528808100451304029865161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK) = N3.frac (145420144749000001528808100451304029865161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998494240522 : Int) * 160132260733694759961078066425616100000000 ≤ (145420144749000001528808100451304029865161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33098786858544868349999123476084702311936 rfl
  have hInt18 : (145420144749000001528808100451304029865161 : Int) * 1099511627776 < ((998494240522 : Int)+1) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127033473875149891611078942949531397688063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK)) = N3.frac (998494240522) 1099511627776 := root129_rdn_cert (998494240522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P02LogDown = N3.frac (499247120261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998494240522 : Int) * 549755813888 = (499247120261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK)) = q11EdgeS000G026082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P02LogUp_exact : rup (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK) = q11EdgeS000G026082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogArgument = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145420144749000001528808100451304029865161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (145420144749000001528808100451304029865161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK) = N3.frac (145420144749000001528808100451304029865161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998494240523 : Int)-1) * 160132260733694759961078066425616100000000 < (145420144749000001528808100451304029865161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33098786858544868349999123476084702311935 rfl
  have hInt18 : (145420144749000001528808100451304029865161 : Int) * 1099511627776 ≤ (998494240523 : Int) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127033473875149891611078942949531397688064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK)) = N3.frac (998494240523) 1099511627776 := root129_rup_cert (998494240523 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P02LogUp = N3.frac (998494240523) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998494240523 : Int) * 1099511627776 = (998494240523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P02LogArgument / pow2z q11EdgeS000G026082P02LogK)) = q11EdgeS000G026082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P02LogY_exact : logCoordinate q11EdgeS000G026082P02LogDown = q11EdgeS000G026082P02LogY := by
  have hBridge1 : q11EdgeS000G026082P02LogDown = N3.frac (499247120261) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499247120261 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50508693627 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P02LogDown - (1 : Rat)) = N3.frac (-50508693627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499247120261 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049002934149 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P02LogDown + (1 : Rat)) = N3.frac (1049002934149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50508693627 : Int) * 549755813888 * (1049002934149 : Int) = (-50508693627 : Int) * 549755813888 * (1049002934149 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P02LogDown - (1 : Rat)) / (q11EdgeS000G026082P02LogDown + (1 : Rat))) = N3.frac (-50508693627) (1049002934149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P02LogDown = ((q11EdgeS000G026082P02LogDown - (1 : Rat)) / (q11EdgeS000G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P02LogDown = N3.frac (-50508693627) (1049002934149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt23 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50508693627 : Int) * 1049002934149 = (-50508693627 : Int) * 1049002934149 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P02LogDown = q11EdgeS000G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P02LogH0 : Rat := ((88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796 : Rat) / 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055)
def q11EdgeS000G026082P02LogH1 : Rat := ((80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087 : Rat) / 241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165)
def q11EdgeS000G026082P02LogH2 : Rat := ((14681579498479205052998364376301758981593485819190268364514391234858706336 : Rat) / 73286318758129754385791353140842566638590270912245029255590208618359043055)
def q11EdgeS000G026082P02LogH3 : Rat := ((13343918389987072345758616254892996389370454353735 : Rat) / 93238984966277420342703502642450637024753712826877)
def q11EdgeS000G026082P02LogH4 : Rat := ((12127438867572478887632372 : Rat) / 108940308429467911805065899)
def q11EdgeS000G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P02LogP1 : Rat := ((2551128131906150415129 : Rat) / 1100407155853211230354201)
def q11EdgeS000G026082P02LogP2 : Rat := ((6508254745402964791726948362636459032086641 : Rat) / 1210895908652953510944201333018839441879918348401)
def q11EdgeS000G026082P02LogP3 : Rat := ((16603391770609204150289354789117005246604635669233882273245191689 : Rat) / 1332478522875086443378024602560773938883459471131727804647094702151982601)
def q11EdgeS000G026082P02LogP4 : Rat := ((42357379831060210060812077474368973282715616846352629915030120333588747917990530662881 : Rat) / 1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801)
def q11EdgeS000G026082P02LogP5 : Rat := ((108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649 : Rat) / 1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001)
def q11EdgeS000G026082P02LogP6 : Rat := ((275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721 : Rat) / 1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201)
theorem q11EdgeS000G026082P02LogH6_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 6 0 = q11EdgeS000G026082P02LogH6 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P02LogH5_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 5 1 = q11EdgeS000G026082P02LogH5 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100407155853211230354201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH6)) = q11EdgeS000G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 5 0 q11EdgeS000G026082P02LogH6 q11EdgeS000G026082P02LogH5 q11EdgeS000G026082P02LogH6_exact hBridge32
theorem q11EdgeS000G026082P02LogH4_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 4 2 = q11EdgeS000G026082P02LogH4 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH4 = N3.frac (12127438867572478887632372) (108940308429467911805065899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12104478714385323533896211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (1 : Int) * (12104478714385323533896211 : Int) = (2551128131906150415129 : Int) * 1100407155853211230354201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH5) = N3.frac (2551128131906150415129) (12104478714385323533896211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12104478714385323533896211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108940308429467911805065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12104478714385323533896211 + (2551128131906150415129 : Int) * 9) * (108940308429467911805065899 : Int) = (12127438867572478887632372 : Int) * 9 * 12104478714385323533896211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH5)) = N3.frac (12127438867572478887632372) (108940308429467911805065899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108940308429467911805065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108940308429467911805065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12127438867572478887632372 : Int) * 108940308429467911805065899 = (12127438867572478887632372 : Int) * 108940308429467911805065899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH5)) = q11EdgeS000G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 4 1 q11EdgeS000G026082P02LogH5 q11EdgeS000G026082P02LogH4 q11EdgeS000G026082P02LogH5_exact hBridge32
theorem q11EdgeS000G026082P02LogH3_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 3 3 = q11EdgeS000G026082P02LogH3 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH3 = N3.frac (13343918389987072345758616254892996389370454353735) (93238984966277420342703502642450637024753712826877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH4 = N3.frac (12127438867572478887632372) (108940308429467911805065899) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108940308429467911805065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13319854995182488620386214663207233860679101832411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (12127438867572478887632372 : Int) * (13319854995182488620386214663207233860679101832411 : Int) = (3437627829226246481771655955108932670193217332 : Int) * 1100407155853211230354201 * 108940308429467911805065899 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH4) = N3.frac (3437627829226246481771655955108932670193217332) (13319854995182488620386214663207233860679101832411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13319854995182488620386214663207233860679101832411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93238984966277420342703502642450637024753712826877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13319854995182488620386214663207233860679101832411 + (3437627829226246481771655955108932670193217332 : Int) * 7) * (93238984966277420342703502642450637024753712826877 : Int) = (13343918389987072345758616254892996389370454353735 : Int) * 7 * 13319854995182488620386214663207233860679101832411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH4)) = N3.frac (13343918389987072345758616254892996389370454353735) (93238984966277420342703502642450637024753712826877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93238984966277420342703502642450637024753712826877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93238984966277420342703502642450637024753712826877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13343918389987072345758616254892996389370454353735 : Int) * 93238984966277420342703502642450637024753712826877 = (13343918389987072345758616254892996389370454353735 : Int) * 93238984966277420342703502642450637024753712826877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH4)) = q11EdgeS000G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 3 2 q11EdgeS000G026082P02LogH4 q11EdgeS000G026082P02LogH3 q11EdgeS000G026082P02LogH4_exact hBridge32
theorem q11EdgeS000G026082P02LogH2_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 2 4 = q11EdgeS000G026082P02LogH2 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH2 = N3.frac (14681579498479205052998364376301758981593485819190268364514391234858706336) (73286318758129754385791353140842566638590270912245029255590208618359043055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH3 = N3.frac (13343918389987072345758616254892996389370454353735) (93238984966277420342703502642450637024753712826877) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93238984966277420342703502642450637024753712826877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657263751625950877158270628168513327718054182449005851118041723671808611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (13343918389987072345758616254892996389370454353735 : Int) * (14657263751625950877158270628168513327718054182449005851118041723671808611 : Int) = (4863149370650835168018749626649130775086327348252502679269902237379545 : Int) * 1100407155853211230354201 * 93238984966277420342703502642450637024753712826877 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH3) = N3.frac (4863149370650835168018749626649130775086327348252502679269902237379545) (14657263751625950877158270628168513327718054182449005851118041723671808611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657263751625950877158270628168513327718054182449005851118041723671808611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73286318758129754385791353140842566638590270912245029255590208618359043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14657263751625950877158270628168513327718054182449005851118041723671808611 + (4863149370650835168018749626649130775086327348252502679269902237379545 : Int) * 5) * (73286318758129754385791353140842566638590270912245029255590208618359043055 : Int) = (14681579498479205052998364376301758981593485819190268364514391234858706336 : Int) * 5 * 14657263751625950877158270628168513327718054182449005851118041723671808611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH3)) = N3.frac (14681579498479205052998364376301758981593485819190268364514391234858706336) (73286318758129754385791353140842566638590270912245029255590208618359043055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73286318758129754385791353140842566638590270912245029255590208618359043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73286318758129754385791353140842566638590270912245029255590208618359043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14681579498479205052998364376301758981593485819190268364514391234858706336 : Int) * 73286318758129754385791353140842566638590270912245029255590208618359043055 = (14681579498479205052998364376301758981593485819190268364514391234858706336 : Int) * 73286318758129754385791353140842566638590270912245029255590208618359043055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH3)) = q11EdgeS000G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 2 3 q11EdgeS000G026082P02LogH3 q11EdgeS000G026082P02LogH2 q11EdgeS000G026082P02LogH3_exact hBridge32
theorem q11EdgeS000G026082P02LogH1_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 1 5 = q11EdgeS000G026082P02LogH1 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH1 = N3.frac (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087) (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH2 = N3.frac (14681579498479205052998364376301758981593485819190268364514391234858706336) (73286318758129754385791353140842566638590270912245029255590208618359043055) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73286318758129754385791353140842566638590270912245029255590208618359043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (14681579498479205052998364376301758981593485819190268364514391234858706336 : Int) * (80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055 : Int) = (37454590479386891086517820540320069408468896950629714711133461946729505053999473698026302557344 : Int) * 1100407155853211230354201 * 73286318758129754385791353140842566638590270912245029255590208618359043055 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH2) = N3.frac (37454590479386891086517820540320069408468896950629714711133461946729505053999473698026302557344) (80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055 + (37454590479386891086517820540320069408468896950629714711133461946729505053999473698026302557344 : Int) * 3) * (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 : Int) = (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087 : Int) * 3 * 80644789587585406340271482962862135127533365817130955763060905331521163215261085714410899059124055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH2)) = N3.frac (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087) (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087 : Int) * 241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 = (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087 : Int) * 241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH2)) = q11EdgeS000G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 1 4 q11EdgeS000G026082P02LogH2 q11EdgeS000G026082P02LogH1 q11EdgeS000G026082P02LogH2_exact hBridge32
theorem q11EdgeS000G026082P02LogH0_exact : hsum (q11EdgeS000G026082P02LogY ^ 2) 0 6 = q11EdgeS000G026082P02LogH0 := by
  have hBridge1 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt2 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge6 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge8 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P02LogH0 = N3.frac (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796) (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P02LogH1 = N3.frac (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087) (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165) := rfl
  have hInt19 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2551128131906150415129 : Int) * (80757153359023567013531036424483095335758772507982844907194305717361351730423084135504977966796087 : Int) * (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) = (68673948595621430847032735563829993687060023824295051018155201659213074365373261827630008456607003786360556537714266741 : Int) * 1100407155853211230354201 * 241934368762756219020814448888586405382600097451392867289182715994563489645783257143232697177372165 := rfl
  have hBridge23 : ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH1) = N3.frac (68673948595621430847032735563829993687060023824295051018155201659213074365373261827630008456607003786360556537714266741) (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 + (68673948595621430847032735563829993687060023824295051018155201659213074365373261827630008456607003786360556537714266741 : Int) * 1) * (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) = (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796 : Int) * 1 * 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH1)) = N3.frac (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796) (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796 : Int) * 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 = (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796 : Int) * 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P02LogY ^ 2) * q11EdgeS000G026082P02LogH1)) = q11EdgeS000G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 0 5 q11EdgeS000G026082P02LogH1 q11EdgeS000G026082P02LogH0 q11EdgeS000G026082P02LogH1_exact hBridge32
theorem q11EdgeS000G026082P02LogP0_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P02LogP0 := by
  have hBridge1 : q11EdgeS000G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P02LogP1_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P02LogP1 := by
  have hBridge1 : q11EdgeS000G026082P02LogP1 = N3.frac (2551128131906150415129) (1100407155853211230354201) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2551128131906150415129 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP0 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2551128131906150415129 : Int) * 1100407155853211230354201 = (2551128131906150415129 : Int) * 1100407155853211230354201 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP0 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 0 q11EdgeS000G026082P02LogP0 q11EdgeS000G026082P02LogP1 q11EdgeS000G026082P02LogP0_exact hBridge19
theorem q11EdgeS000G026082P02LogP2_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P02LogP2 := by
  have hBridge1 : q11EdgeS000G026082P02LogP2 = N3.frac (6508254745402964791726948362636459032086641) (1210895908652953510944201333018839441879918348401) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP1 = N3.frac (2551128131906150415129) (1100407155853211230354201) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1210895908652953510944201333018839441879918348401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2551128131906150415129 : Int) * (2551128131906150415129 : Int) * (1210895908652953510944201333018839441879918348401 : Int) = (6508254745402964791726948362636459032086641 : Int) * 1100407155853211230354201 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP1 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (6508254745402964791726948362636459032086641) (1210895908652953510944201333018839441879918348401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1210895908652953510944201333018839441879918348401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1210895908652953510944201333018839441879918348401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6508254745402964791726948362636459032086641 : Int) * 1210895908652953510944201333018839441879918348401 = (6508254745402964791726948362636459032086641 : Int) * 1210895908652953510944201333018839441879918348401 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP1 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 1 q11EdgeS000G026082P02LogP1 q11EdgeS000G026082P02LogP2 q11EdgeS000G026082P02LogP1_exact hBridge19
theorem q11EdgeS000G026082P02LogP3_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P02LogP3 := by
  have hBridge1 : q11EdgeS000G026082P02LogP3 = N3.frac (16603391770609204150289354789117005246604635669233882273245191689) (1332478522875086443378024602560773938883459471131727804647094702151982601) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP2 = N3.frac (6508254745402964791726948362636459032086641) (1210895908652953510944201333018839441879918348401) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1210895908652953510944201333018839441879918348401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1332478522875086443378024602560773938883459471131727804647094702151982601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6508254745402964791726948362636459032086641 : Int) * (2551128131906150415129 : Int) * (1332478522875086443378024602560773938883459471131727804647094702151982601 : Int) = (16603391770609204150289354789117005246604635669233882273245191689 : Int) * 1210895908652953510944201333018839441879918348401 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP2 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (16603391770609204150289354789117005246604635669233882273245191689) (1332478522875086443378024602560773938883459471131727804647094702151982601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1332478522875086443378024602560773938883459471131727804647094702151982601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1332478522875086443378024602560773938883459471131727804647094702151982601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16603391770609204150289354789117005246604635669233882273245191689 : Int) * 1332478522875086443378024602560773938883459471131727804647094702151982601 = (16603391770609204150289354789117005246604635669233882273245191689 : Int) * 1332478522875086443378024602560773938883459471131727804647094702151982601 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP2 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 2 q11EdgeS000G026082P02LogP2 q11EdgeS000G026082P02LogP3 q11EdgeS000G026082P02LogP2_exact hBridge19
theorem q11EdgeS000G026082P02LogP4_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P02LogP4 := by
  have hBridge1 : q11EdgeS000G026082P02LogP4 = N3.frac (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881) (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP3 = N3.frac (16603391770609204150289354789117005246604635669233882273245191689) (1332478522875086443378024602560773938883459471131727804647094702151982601) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1332478522875086443378024602560773938883459471131727804647094702151982601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16603391770609204150289354789117005246604635669233882273245191689 : Int) * (2551128131906150415129 : Int) * (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 : Int) = (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881 : Int) * 1332478522875086443378024602560773938883459471131727804647094702151982601 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP3 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881) (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881 : Int) * 1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 = (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881 : Int) * 1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP3 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 3 q11EdgeS000G026082P02LogP3 q11EdgeS000G026082P02LogP4 q11EdgeS000G026082P02LogP3_exact hBridge19
theorem q11EdgeS000G026082P02LogP5_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P02LogP5 := by
  have hBridge1 : q11EdgeS000G026082P02LogP5 = N3.frac (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649) (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP4 = N3.frac (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881) (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42357379831060210060812077474368973282715616846352629915030120333588747917990530662881 : Int) * (2551128131906150415129 : Int) * (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 : Int) = (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649 : Int) * 1466268901592461933459481508415675184136970287584199195692016460573112058459292467534743619256801 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP4 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649) (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649 : Int) * 1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 = (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649 : Int) * 1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP4 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 4 q11EdgeS000G026082P02LogP4 q11EdgeS000G026082P02LogP5 q11EdgeS000G026082P02LogP4_exact hBridge19
theorem q11EdgeS000G026082P02LogP6_exact : (q11EdgeS000G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P02LogP6 := by
  have hBridge1 : q11EdgeS000G026082P02LogP6 = N3.frac (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721) (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201) := rfl
  have hBridge2 : q11EdgeS000G026082P02LogP5 = N3.frac (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649) (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001) := rfl
  have hBridge3 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hInt4 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge8 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge10 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge9.trans hBridge8
  have hInt11 : (1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108059103280851886758598852784212925553379581207197965007839221102358806535473591653944250413071621701126649 : Int) * (2551128131906150415129 : Int) * (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 : Int) = (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721 : Int) * 1613492791717373099201754670638895669031139989380381933324407426746434914564523074190178785094173125225175591759608171001 * 1100407155853211230354201 := rfl
  have hBridge15 : (q11EdgeS000G026082P02LogP5 * (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721) (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721 : Int) * 1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 = (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721 : Int) * 1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 := rfl
  have hBridge19 : (q11EdgeS000G026082P02LogP5 * (q11EdgeS000G026082P02LogY ^ 2)) = q11EdgeS000G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02LogY ^ 2) 5 q11EdgeS000G026082P02LogP5 q11EdgeS000G026082P02LogP6 q11EdgeS000G026082P02LogP5_exact hBridge19
def q11EdgeS000G026082P02LogPositive : QI := ⟨((1418283534651 : Rat) / 1099511627776), ((1418283534653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P02LogPositive_exact : logPos q11EdgeS000G026082P02LogArgument q11EdgeS000G026082P02LogK = q11EdgeS000G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P02LogArgument q11EdgeS000G026082P02LogK q11EdgeS000G026082P02LogDown q11EdgeS000G026082P02LogUp q11EdgeS000G026082P02LogY q11EdgeS000G026082P02LogH0 q11EdgeS000G026082P02LogP6 q11EdgeS000G026082P02LogPositive
    q11EdgeS000G026082P02LogDown_exact q11EdgeS000G026082P02LogUp_exact q11EdgeS000G026082P02LogY_exact q11EdgeS000G026082P02LogH0_exact q11EdgeS000G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02LogDown = N3.frac (499247120261) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P02LogUp = N3.frac (998494240523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P02LogY = N3.frac (-50508693627) (1049002934149) := rfl
  have hBridge7 : q11EdgeS000G026082P02LogH0 = N3.frac (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796) (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055) := rfl
  have hBridge8 : q11EdgeS000G026082P02LogP6 = N3.frac (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721) (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499247120261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499247120260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049002934149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049002934148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50508693627 : Int) * 1 < (0 : Int) * 1049002934149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50508693626 rfl
  have hBridge16 : q11EdgeS000G026082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P02LogY) = N3.frac (50508693627) (1049002934149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50508693627) (1049002934149))
  have hInt18 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50508693627 : Int) * (88810777493051141886943539620703091790399759439745301383860563672713133375414142342287463188636128891171018103316163671796 : Int) * (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) = (-4485716351172187247010137914149028249572960349396596594510192333032593553517981289809565644557862742147440178642066743615731544844092 : Int) * 1049002934149 * 88742103544455520456096506885139261796712699415921006332842408471053920301048769080459833180179521887384657546778449405055 := rfl
  have hBridge22 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0) = N3.frac (-4485716351172187247010137914149028249572960349396596594510192333032593553517981289809565644557862742147440178642066743615731544844092) (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4485716351172187247010137914149028249572960349396596594510192333032593553517981289809565644557862742147440178642066743615731544844092 : Int) * (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) = (-8971432702344374494020275828298056499145920698793193189020384666065187107035962579619131289115725484294880357284133487231463089688184 : Int) * 1 * 93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) = N3.frac (-8971432702344374494020275828298056499145920698793193189020384666065187107035962579619131289115725484294880357284133487231463089688184) (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1862503675184273711445354024100722882466358807557492606564902424489167432014927778689057780490298073768879270739115931372035134558808221550756884316741788949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50508693627 : Int) * (275672618288333443250699362545200515733833091686404147777266875434093907749423778619212387676333596461561848390148177158354672721 : Int) * (1862503675184273711445354024100722882466358807557492606564902424489167432014927778689057780490298073768879270739115931372035134558808221550756884316741788949 : Int) = (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 1049002934149 * 1775499013923372266154950102783635605304796127831495639570832291106931661489513966533024205513687788357834841169089180105039483829658515006725201 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) = N3.frac (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067) (1862503675184273711445354024100722882466358807557492606564902424489167432014927778689057780490298073768879270739115931372035134558808221550756884316741788949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049002934149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50508693627 : Int) * (-50508693627 : Int) * (1100407155853211230354201 : Int) = (2551128131906150415129 : Int) * 1049002934149 * 1049002934149 := rfl
  have hBridge37 : (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) = N3.frac (2551128131906150415129) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P02LogY ^ 2) = (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogY) := pow_two q11EdgeS000G026082P02LogY
  have hBridge39 : (q11EdgeS000G026082P02LogY ^ 2) = N3.frac (2551128131906150415129) (1100407155853211230354201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100407155853211230354201 - (2551128131906150415129 : Int) * 1) * (1100407155853211230354201 : Int) = (1097856027721305079939072 : Int) * 1 * 1100407155853211230354201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2)) = N3.frac (1097856027721305079939072) (1100407155853211230354201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1862503675184273711445354024100722882466358807557492606564902424489167432014927778689057780490298073768879270739115931372035134558808221550756884316741788949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100407155853211230354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1858185741139345508544439540948430450725905373779186277131171245369645358455219066014350095463067451695054339312689038759548814570080617527168795609795657728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1097856027721305079939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 1100407155853211230354201 * (1858185741139345508544439540948430450725905373779186277131171245369645358455219066014350095463067451695054339312689038759548814570080617527168795609795657728 : Int) = (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 1862503675184273711445354024100722882466358807557492606564902424489167432014927778689057780490298073768879270739115931372035134558808221550756884316741788949 * (1097856027721305079939072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))) = N3.frac (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067) (1858185741139345508544439540948430450725905373779186277131171245369645358455219066014350095463067451695054339312689038759548814570080617527168795609795657728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1858185741139345508544439540948430450725905373779186277131171245369645358455219066014350095463067451695054339312689038759548814570080617527168795609795657728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * (929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 : Int) = (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 1 * 1858185741139345508544439540948430450725905373779186277131171245369645358455219066014350095463067451695054339312689038759548814570080617527168795609795657728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2)))) = N3.frac (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067) (929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G026082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G026082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998494240523 : Int) * 549755813888 - (499247120261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998494240522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499247120261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998494240522 : Int) = (1 : Int) * 1099511627776 * (499247120261 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) / q11EdgeS000G026082P02LogDown) = N3.frac (1) (998494240522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8971432702344374494020275828298056499145920698793193189020384666065187107035962579619131289115725484294880357284133487231463089688184 : Int) * 929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 - (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195) * (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) = (-4924670734782405040981384545594434350593477061849539888580327344765222400574517918543627168242407333348794842295830326736193180925847553511815608809488861309 : Int) * 93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 * 929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) = N3.frac (-4924670734782405040981384545594434350593477061849539888580327344765222400574517918543627168242407333348794842295830326736193180925847553511815608809488861309) (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4924670734782405040981384545594434350593477061849539888580327344765222400574517918543627168242407333348794842295830326736193180925847553511815608809488861309 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) * (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Int) = (6286155764935133871350870201159306870584201389467864258010171529070007596376884209470549556837648229300081364004297670899661441693347092171078483695519201684736893572391443 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogK : Rat) * L2.lo)) = N3.frac (6286155764935133871350870201159306870584201389467864258010171529070007596376884209470549556837648229300081364004297670899661441693347092171078483695519201684736893572391443) (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8971432702344374494020275828298056499145920698793193189020384666065187107035962579619131289115725484294880357284133487231463089688184 : Int) * 929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 + (13923863818478351033567565056279731788482568706342787861384005646716221816862846720066471585187084062324078682249817445223855627868843449067 : Int) * 93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195) * (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) = (-4924670734782403509356364512975820658161320871079043155497769647058557648333896779759227313329268126036920471716583471087538133445928578887696543236709463939 : Int) * 93090727000688213819066126457620666149231483250071414168356496989355535330189356167347113668147384250430472114376149648343238392723195 * 929092870569672754272219770474215225362952686889593138565585622684822679227609533007175047731533725847527169656344519379774407285040308763584397804897828864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) = N3.frac (-4924670734782403509356364512975820658161320871079043155497769647058557648333896779759227313329268126036920471716583471087538133445928578887696543236709463939) (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998494240522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4924670734782403509356364512975820658161320871079043155497769647058557648333896779759227313329268126036920471716583471087538133445928578887696543236709463939 : Int) * 998494240522 + (1 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) * (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) = (-4924670734731226340968675546851590991038520091420203670557913197328309687676181005761181125012333501232480457346849794075943185070627956874323394192788731779 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 * 998494240522 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) / q11EdgeS000G026082P02LogDown)) = N3.frac (-4924670734731226340968675546851590991038520091420203670557913197328309687676181005761181125012333501232480457346849794075943185070627956874323394192788731779) (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4924670734731226340968675546851590991038520091420203670557913197328309687676181005761181125012333501232480457346849794075943185070627956874323394192788731779 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520) * (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Int) = (6286155764940014652535534852506038758642377539330296727646358027997578698341887350041931749253373067628166656839480742274886316620621557137782604276006888175176717081468397 : Int) * 51100107881332001484972087376081837394962397778927622621107209247665247357518524315394627625234354921613994331098948565887592400677216981997141879269380587520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) / q11EdgeS000G026082P02LogDown)) + ((q11EdgeS000G026082P02LogK : Rat) * L2.hi)) = N3.frac (6286155764940014652535534852506038758642377539330296727646358027997578698341887350041931749253373067628166656839480742274886316620621557137782604276006888175176717081468397) (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418283534651 : Int) * 4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 ≤ (6286155764935133871350870201159306870584201389467864258010171529070007596376884209470549556837648229300081364004297670899661441693347092171078483695519201684736893572391443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3549794769650760489962394539373347226192242670142055173525905437594870710601365442101797033498985899873721095683864326019083862357646136968563509191951426061787185983520768 rfl
  have hInt115 : (6286155764935133871350870201159306870584201389467864258010171529070007596376884209470549556837648229300081364004297670899661441693347092171078483695519201684736893572391443 : Int) * 1099511627776 < ((1418283534651 : Int)+1) * 4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1323491275550731961225891991701351927227480628782164207912083725581212602150263845178726993870928624358570538980570923871013984691801588517919290268400573938212814016479231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogK : Rat) * L2.lo))) = N3.frac (1418283534651) 1099511627776 := root129_rdn_cert (1418283534651 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418283534653 : Int)-1) * 4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 < (6286155764940014652535534852506038758642377539330296727646358027997578698341887350041931749253373067628166656839480742274886316620621557137782604276006888175176717081468397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4042984389618372489706796824989722393756162531776947741056096921937462672442317260054531695156566038219198351752122185462542609968531672700678906759454434701141189771395071 rfl
  have hInt119 : (6286155764940014652535534852506038758642377539330296727646358027997578698341887350041931749253373067628166656839480742274886316620621557137782604276006888175176717081468397 : Int) * 1099511627776 ≤ (1418283534653 : Int) * 4873286045201492451188286531074699153419723298924219381437989163176083312751629287280524027369914524232291634664435249890097847049447725486482799460352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 830301655583119961481489706084976759663560767147271640381892241238620640309312027225992332213348486013093282912313064427555237080916052785803892700897565298858810228604928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) / q11EdgeS000G026082P02LogDown)) + ((q11EdgeS000G026082P02LogK : Rat) * L2.hi))) = N3.frac (1418283534653) 1099511627776 := root129_rup_cert (1418283534653 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P02LogPositive.lo = N3.frac (1418283534651) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G026082P02LogPositive.hi = N3.frac (1418283534653) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418283534651 : Int) * 1099511627776 = (1418283534651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogK : Rat) * L2.lo))) = q11EdgeS000G026082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418283534653 : Int) * 1099511627776 = (1418283534653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P02LogY * q11EdgeS000G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P02LogY) * q11EdgeS000G026082P02LogP6) / ((1 : Rat) - (q11EdgeS000G026082P02LogY ^ 2))))) + ((q11EdgeS000G026082P02LogUp - q11EdgeS000G026082P02LogDown) / q11EdgeS000G026082P02LogDown)) + ((q11EdgeS000G026082P02LogK : Rat) * L2.hi))) = q11EdgeS000G026082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P02LogValue : QI := ⟨((1418283534651 : Rat) / 1099511627776), ((1418283534653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P02LogValue_exact : logI q11EdgeS000G026082P02LogArgument = q11EdgeS000G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P02LogArgument q11EdgeS000G026082P02LogK q11EdgeS000G026082P02LogPositive q11EdgeS000G026082P02LogValue q11EdgeS000G026082P02LogK_exact q11EdgeS000G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02LogArgument = N3.frac (145420144749000001528808100451304029865161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (145420144749000001528808100451304029865161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145420144749000001528808100451304029865160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P02LogPositive.lo = N3.frac (1418283534651) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P02LogPositive.hi = N3.frac (1418283534653) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P02LogValue.lo = N3.frac (1418283534651) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P02LogValue.hi = N3.frac (1418283534653) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418283534651 : Int) * 1099511627776 = (1418283534651 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P02LogPositive.lo = q11EdgeS000G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418283534653 : Int) * 1099511627776 = (1418283534653 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P02LogPositive.hi = q11EdgeS000G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P02AtanMagnitude : Rat := ((381226263647065595869 : Rat) / 9310244610000000000)
def q11EdgeS000G026082P02AtanReduced : Rat := ((9310244610000000000 : Rat) / 381226263647065595869)
def q11EdgeS000G026082P02AtanRatio : Rat := ((9310244610000000000 : Rat) / 381226263647065595869)
def q11EdgeS000G026082P02AtanDown : Rat := ((26852090693 : Rat) / 1099511627776)
def q11EdgeS000G026082P02AtanUp : Rat := ((13426045347 : Rat) / 549755813888)
def q11EdgeS000G026082P02AtanIndex : Nat := 0
theorem q11EdgeS000G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P02AtanArgument = q11EdgeS000G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P02AtanArgument = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (381226263647065595869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381226263647065595869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P02AtanMagnitude = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381226263647065595869 : Int) * 9310244610000000000 = (381226263647065595869 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P02AtanArgument = q11EdgeS000G026082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P02AtanMagnitude = q11EdgeS000G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P02AtanMagnitude = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (381226263647065595869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371916019037065595868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (381226263647065595869 : Int) = (9310244610000000000 : Int) * 1 * (381226263647065595869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P02AtanMagnitude) = N3.frac (9310244610000000000) (381226263647065595869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P02AtanReduced = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hInt14 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 381226263647065595869 = (9310244610000000000 : Int) * 381226263647065595869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P02AtanMagnitude) = q11EdgeS000G026082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P02AtanIndex_exact : atIdx q11EdgeS000G026082P02AtanReduced = q11EdgeS000G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P02AtanReduced = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (381226263647065595869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381226263647065595868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 381226263647065595869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306744306767065595868 rfl
  have hBridge13 : q11EdgeS000G026082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P02AtanIndex]
theorem q11EdgeS000G026082P02AtanRatio_exact : (q11EdgeS000G026082P02AtanReduced - (q11EdgeS000G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P02AtanReduced * ((q11EdgeS000G026082P02AtanIndex : Rat) / 4)) = q11EdgeS000G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P02AtanReduced = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 381226263647065595869) * (381226263647065595869 : Int) = (9310244610000000000 : Int) * 381226263647065595869 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P02AtanReduced - ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (381226263647065595869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 381226263647065595869 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P02AtanReduced * ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P02AtanReduced * ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (381226263647065595869 : Int) = (9310244610000000000 : Int) * 381226263647065595869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P02AtanReduced - ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P02AtanReduced * ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (381226263647065595869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P02AtanRatio = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hInt35 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (381226263647065595869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 381226263647065595869 = (9310244610000000000 : Int) * 381226263647065595869 := rfl
  have hBridge38 : ((q11EdgeS000G026082P02AtanReduced - ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P02AtanReduced * ((q11EdgeS000G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P02AtanDown_exact : rdn q11EdgeS000G026082P02AtanRatio = q11EdgeS000G026082P02AtanDown := by
  have hBridge1 : q11EdgeS000G026082P02AtanRatio = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hInt2 : 0 < (381226263647065595869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26852090693 : Int) * 381226263647065595869 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129295963765525852783 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((26852090693 : Int)+1) * 381226263647065595869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251930299881539743085 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P02AtanRatio) = N3.frac (26852090693) 1099511627776 := root129_rdn_cert (26852090693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26852090693 : Int) * 1099511627776 = (26852090693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P02AtanRatio) = q11EdgeS000G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P02AtanUp_exact : rup q11EdgeS000G026082P02AtanRatio = q11EdgeS000G026082P02AtanUp := by
  have hBridge1 : q11EdgeS000G026082P02AtanRatio = N3.frac (9310244610000000000) (381226263647065595869) := rfl
  have hInt2 : 0 < (381226263647065595869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26852090694 : Int)-1) * 381226263647065595869 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129295963765525852782 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (26852090694 : Int) * 381226263647065595869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251930299881539743086 rfl
  have hBridge5 : (rup q11EdgeS000G026082P02AtanRatio) = N3.frac (26852090694) 1099511627776 := root129_rup_cert (26852090694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P02AtanUp = N3.frac (13426045347) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26852090694 : Int) * 549755813888 = (13426045347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P02AtanRatio) = q11EdgeS000G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P02AtanH0 : Rat := ((8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G026082P02AtanH1 : Rat := ((2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G026082P02AtanH2 : Rat := ((1223903629965327935475397015563459239955417823841044834045267017258567247213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G026082P02AtanH3 : Rat := ((144621575677102229814130414760011318106628898988239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G026082P02AtanH4 : Rat := ((13291694702789655046785695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P02AtanP1 : Rat := ((721034774585097220249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P02AtanP2 : Rat := ((519891146160981960282870634595106815622001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P02AtanP3 : Rat := ((374859595380971459801493716912261954339536771900440953027098249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P02AtanP4 : Rat := ((270286803856579507659491388315310395179409604498907121023505176437026293460515244001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P02AtanP5 : Rat := ((194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P02AtanP6 : Rat := ((140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P02AtanH6_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 6 0 = q11EdgeS000G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P02AtanH5_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 5 1 = q11EdgeS000G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-721034774585097220249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH6)) = q11EdgeS000G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 5 0 q11EdgeS000G026082P02AtanH6 q11EdgeS000G026082P02AtanH5 q11EdgeS000G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10a6d1d0d2adbfbc : q11EdgeS000G026082P02AtanH4 = N3.frac (13291694702789655046785695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanH4_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 4 2 = q11EdgeS000G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH4 = N3.frac (13291694702789655046785695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10a6d1d0d2adbfbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-721034774585097220249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-721034774585097220249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH5) = N3.frac (-721034774585097220249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-721034774585097220249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291694702789655046785695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH5)) = N3.frac (13291694702789655046785695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291694702789655046785695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291694702789655046785695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH5)) = q11EdgeS000G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 4 1 q11EdgeS000G026082P02AtanH5 q11EdgeS000G026082P02AtanH4 q11EdgeS000G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b0d18b983808f3b : q11EdgeS000G026082P02AtanH3 = N3.frac (144621575677102229814130414760011318106628898988239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanH3_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 3 3 = q11EdgeS000G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH3 = N3.frac (144621575677102229814130414760011318106628898988239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b0d18b983808f3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH4 = N3.frac (13291694702789655046785695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10a6d1d0d2adbfbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-721034774585097220249 : Int) * (13291694702789655046785695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9583774093879869719197668414385834186917538055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH4) = N3.frac (-9583774093879869719197668414385834186917538055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9583774093879869719197668414385834186917538055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144621575677102229814130414760011318106628898988239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH4)) = N3.frac (144621575677102229814130414760011318106628898988239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144621575677102229814130414760011318106628898988239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144621575677102229814130414760011318106628898988239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH4)) = q11EdgeS000G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 3 2 q11EdgeS000G026082P02AtanH4 q11EdgeS000G026082P02AtanH3 q11EdgeS000G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d72ee8ea78747f40 : q11EdgeS000G026082P02AtanH2 = N3.frac (1223903629965327935475397015563459239955417823841044834045267017258567247213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanH2_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 2 4 = q11EdgeS000G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH2 = N3.frac (1223903629965327935475397015563459239955417823841044834045267017258567247213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d72ee8ea78747f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH3 = N3.frac (144621575677102229814130414760011318106628898988239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b0d18b983808f3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-721034774585097220249 : Int) * (144621575677102229814130414760011318106628898988239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-104277185218480985165630490276658302605703338751820786601216047443651511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH3) = N3.frac (-104277185218480985165630490276658302605703338751820786601216047443651511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-104277185218480985165630490276658302605703338751820786601216047443651511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223903629965327935475397015563459239955417823841044834045267017258567247213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH3)) = N3.frac (1223903629965327935475397015563459239955417823841044834045267017258567247213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223903629965327935475397015563459239955417823841044834045267017258567247213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223903629965327935475397015563459239955417823841044834045267017258567247213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH3)) = q11EdgeS000G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 2 3 q11EdgeS000G026082P02AtanH3 q11EdgeS000G026082P02AtanH2 q11EdgeS000G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd488fb810fe4d0f : q11EdgeS000G026082P02AtanH1 = N3.frac (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanH1_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 1 5 = q11EdgeS000G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH1 = N3.frac (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd488fb810fe4d0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH2 = N3.frac (1223903629965327935475397015563459239955417823841044834045267017258567247213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d72ee8ea78747f40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-721034774585097220249 : Int) * (1223903629965327935475397015563459239955417823841044834045267017258567247213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-882477077945932467536763544973434143875317052445328817256440701990352384290978789686762292416037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH2) = N3.frac (-882477077945932467536763544973434143875317052445328817256440701990352384290978789686762292416037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-882477077945932467536763544973434143875317052445328817256440701990352384290978789686762292416037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH2)) = N3.frac (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH2)) = q11EdgeS000G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 1 4 q11EdgeS000G026082P02AtanH2 q11EdgeS000G026082P02AtanH1 q11EdgeS000G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2009c8b49c95b3f : q11EdgeS000G026082P02AtanH0 = N3.frac (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanH0_exact : hsum (-q11EdgeS000G026082P02AtanDown ^ 2) 0 6 = q11EdgeS000G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge8 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (-721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P02AtanH0 = N3.frac (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2009c8b49c95b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P02AtanH1 = N3.frac (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd488fb810fe4d0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-721034774585097220249 : Int) * (2466182549410705212698713307080859258222248406269488620471576616332673430892348856486834448119329243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1778203378600048220505634392454631406490083202046614550512343234801771129789945773115954229767955953218171627925717441507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH1) = N3.frac (-1778203378600048220505634392454631406490083202046614550512343234801771129789945773115954229767955953218171627925717441507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1778203378600048220505634392454631406490083202046614550512343234801771129789945773115954229767955953218171627925717441507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH1)) = N3.frac (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P02AtanDown ^ 2)) * q11EdgeS000G026082P02AtanH1)) = q11EdgeS000G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P02AtanDown ^ 2) 0 5 q11EdgeS000G026082P02AtanH1 q11EdgeS000G026082P02AtanH0 q11EdgeS000G026082P02AtanH1_exact hBridge33
theorem q11EdgeS000G026082P02AtanP0_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c077c033b3c9a20 : q11EdgeS000G026082P02AtanP1 = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP1_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP1 = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c077c033b3c9a20
  have hBridge2 : q11EdgeS000G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP0 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (721034774585097220249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (721034774585097220249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP0 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 0 q11EdgeS000G026082P02AtanP0 q11EdgeS000G026082P02AtanP1 q11EdgeS000G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a37c2985e9505991 : q11EdgeS000G026082P02AtanP2 = N3.frac (519891146160981960282870634595106815622001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP2_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP2 = N3.frac (519891146160981960282870634595106815622001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a37c2985e9505991
  have hBridge2 : q11EdgeS000G026082P02AtanP1 = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c077c033b3c9a20
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (721034774585097220249 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (519891146160981960282870634595106815622001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP1 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (519891146160981960282870634595106815622001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (519891146160981960282870634595106815622001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (519891146160981960282870634595106815622001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP1 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 1 q11EdgeS000G026082P02AtanP1 q11EdgeS000G026082P02AtanP2 q11EdgeS000G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2891a98078cfa764 : q11EdgeS000G026082P02AtanP3 = N3.frac (374859595380971459801493716912261954339536771900440953027098249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP3_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP3 = N3.frac (374859595380971459801493716912261954339536771900440953027098249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2891a98078cfa764
  have hBridge2 : q11EdgeS000G026082P02AtanP2 = N3.frac (519891146160981960282870634595106815622001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a37c2985e9505991
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (519891146160981960282870634595106815622001 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (374859595380971459801493716912261954339536771900440953027098249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP2 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (374859595380971459801493716912261954339536771900440953027098249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374859595380971459801493716912261954339536771900440953027098249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (374859595380971459801493716912261954339536771900440953027098249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP2 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 2 q11EdgeS000G026082P02AtanP2 q11EdgeS000G026082P02AtanP3 q11EdgeS000G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd36403502be14bc : q11EdgeS000G026082P02AtanP4 = N3.frac (270286803856579507659491388315310395179409604498907121023505176437026293460515244001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP4_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP4 = N3.frac (270286803856579507659491388315310395179409604498907121023505176437026293460515244001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd36403502be14bc
  have hBridge2 : q11EdgeS000G026082P02AtanP3 = N3.frac (374859595380971459801493716912261954339536771900440953027098249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2891a98078cfa764
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374859595380971459801493716912261954339536771900440953027098249 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (270286803856579507659491388315310395179409604498907121023505176437026293460515244001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP3 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (270286803856579507659491388315310395179409604498907121023505176437026293460515244001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270286803856579507659491388315310395179409604498907121023505176437026293460515244001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (270286803856579507659491388315310395179409604498907121023505176437026293460515244001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP3 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 3 q11EdgeS000G026082P02AtanP3 q11EdgeS000G026082P02AtanP4 q11EdgeS000G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3f9b22d02963592 : q11EdgeS000G026082P02AtanP5 = N3.frac (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP5_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP5 = N3.frac (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3f9b22d02963592
  have hBridge2 : q11EdgeS000G026082P02AtanP4 = N3.frac (270286803856579507659491388315310395179409604498907121023505176437026293460515244001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd36403502be14bc
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270286803856579507659491388315310395179409604498907121023505176437026293460515244001 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP4 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP4 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 4 q11EdgeS000G026082P02AtanP4 q11EdgeS000G026082P02AtanP5 q11EdgeS000G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1cce7e444d82d21d : q11EdgeS000G026082P02AtanP6 = N3.frac (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanP6_exact : (q11EdgeS000G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P02AtanP6 = N3.frac (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1cce7e444d82d21d
  have hBridge2 : q11EdgeS000G026082P02AtanP5 = N3.frac (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3f9b22d02963592
  have hBridge3 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26852090693 : Int) * (26852090693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (721034774585097220249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P02AtanDown ^ 2) = (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanDown) := pow_two q11EdgeS000G026082P02AtanDown
  have hBridge10 : (q11EdgeS000G026082P02AtanDown ^ 2) = N3.frac (721034774585097220249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194886184692055191324764004929701486852478244980385128487456744649385685261126665185287086878275072976249 : Int) * (721034774585097220249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P02AtanP5 * (q11EdgeS000G026082P02AtanDown ^ 2)) = N3.frac (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P02AtanP5 * (q11EdgeS000G026082P02AtanDown ^ 2)) = q11EdgeS000G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P02AtanDown ^ 2) 5 q11EdgeS000G026082P02AtanP5 q11EdgeS000G026082P02AtanP6 q11EdgeS000G026082P02AtanP5_exact hBridge19
def q11EdgeS000G026082P02AtanSeries : QI := ⟨((3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Rat) / (45045 * 2 ^ 520)), ((3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082P02AtanShifted : QI := ⟨((3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Rat) / (45045 * 2 ^ 520)), ((3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082P02AtanPositive : QI := ⟨((4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G026082P02AtanValue : QI := ⟨((1700262072003 : Rat) / 1099511627776), ((1700262072005 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e41b353411d3babe : q11EdgeS000G026082P02AtanSeries.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3afc52ad62a622d5 : q11EdgeS000G026082P02AtanSeries.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanSeries_exact : atser q11EdgeS000G026082P02AtanRatio = q11EdgeS000G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P02AtanRatio q11EdgeS000G026082P02AtanDown q11EdgeS000G026082P02AtanUp q11EdgeS000G026082P02AtanH0 q11EdgeS000G026082P02AtanP6 q11EdgeS000G026082P02AtanSeries
    q11EdgeS000G026082P02AtanDown_exact q11EdgeS000G026082P02AtanUp_exact q11EdgeS000G026082P02AtanH0_exact q11EdgeS000G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02AtanDown = N3.frac (26852090693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P02AtanUp = N3.frac (13426045347) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P02AtanH0 = N3.frac (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2009c8b49c95b3f
  have hBridge7 : q11EdgeS000G026082P02AtanP6 = N3.frac (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1cce7e444d82d21d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26852090693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26852090693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26852090693 : Int) * (8945717624192538214937254296597981513145940488951212857407722327178542239158564793618605194885909629972186319257644347106333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (240211220958786527041363479676652920951732165754098732099459836807959235009417077845963614345237385171815218112200118442038025830658769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) = N3.frac (240211220958786527041363479676652920951732165754098732099459836807959235009417077845963614345237385171815218112200118442038025830658769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26852090693 : Int) * (140519716249185639400632683416831476540441495324095867026683711920515159969073764589024364310198231818776913309116909098866001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) = N3.frac (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat)) = N3.frac (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((240211220958786527041363479676652920951732165754098732099459836807959235009417077845963614345237385171815218112200118442038025830658769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) - ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat))) = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((240211220958786527041363479676652920951732165754098732099459836807959235009417077845963614345237385171815218112200118442038025830658769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3773248164877758576578982976688715930761036914703157649626979283515558282770971801951414102844115305606036016511005986862586762306228693 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3775168113317013295268276249257739913067997350076231054897582598836097722559552761778814727324102315823325918091926853466917992703680018781187810070526289566717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) + ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat))) = N3.frac (3775168113317013295268276249257739913067997350076231054897582598836097722559552761778814727324102315823325918091926853466917992703680018781187810070526289566717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13426045347 : Int) * 1099511627776 - (26852090693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P02AtanUp - q11EdgeS000G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3775168113317013295268276249257739913067997350076231054897582598836097722559552761778814727324102315823325918091926853466917992703680018781187810070526289566717 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) + ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P02AtanUp - q11EdgeS000G026082P02AtanDown)) = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P02AtanSeries.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41b353411d3babe
  have hBridge52 : q11EdgeS000G026082P02AtanSeries.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afc52ad62a622d5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) - ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat))) = q11EdgeS000G026082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanH0) + ((q11EdgeS000G026082P02AtanDown * q11EdgeS000G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P02AtanUp - q11EdgeS000G026082P02AtanDown)) = q11EdgeS000G026082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d274c490b254bb70 : q11EdgeS000G026082P02AtanShifted.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc23f2220d266bb2 : q11EdgeS000G026082P02AtanShifted.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanShifted_exact : atanS q11EdgeS000G026082P02AtanReduced = q11EdgeS000G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P02AtanReduced q11EdgeS000G026082P02AtanRatio q11EdgeS000G026082P02AtanIndex q11EdgeS000G026082P02AtanSeries q11EdgeS000G026082P02AtanShifted
    q11EdgeS000G026082P02AtanIndex_exact q11EdgeS000G026082P02AtanRatio_exact q11EdgeS000G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02AtanSeries.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41b353411d3babe
  have hBridge5 : q11EdgeS000G026082P02AtanSeries.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afc52ad62a622d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P02AtanSeries.lo) = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P02AtanSeries.hi) = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P02AtanShifted.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d274c490b254bb70
  have hBridge17 : q11EdgeS000G026082P02AtanShifted.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc23f2220d266bb2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P02AtanSeries.lo) = q11EdgeS000G026082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P02AtanSeries.hi) = q11EdgeS000G026082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_069e0c778efe598b : q11EdgeS000G026082P02AtanPositive.lo = N3.frac (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20c4aca648fd1b86 : q11EdgeS000G026082P02AtanPositive.hi = N3.frac (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P02AtanPositive_exact : atanP q11EdgeS000G026082P02AtanMagnitude = q11EdgeS000G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P02AtanMagnitude q11EdgeS000G026082P02AtanReduced q11EdgeS000G026082P02AtanShifted q11EdgeS000G026082P02AtanPositive
    q11EdgeS000G026082P02AtanReduced_exact q11EdgeS000G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02AtanMagnitude = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (381226263647065595869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371916019037065595868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P02AtanShifted.lo = N3.frac (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d274c490b254bb70
  have hBridge24 : q11EdgeS000G026082P02AtanShifted.hi = N3.frac (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc23f2220d266bb2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3775168113457632458717260119320323960284030526318676658233926224326548447805877631753951069682421504235820913932821257579281754032005472845661350882148130544637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P02AtanShifted.hi) = N3.frac (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3775168113317013295242127639475137046132304998047778253497408613017204840047637795344051908424499481235802618359217134399068163109258747292230083807744124724227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P02AtanShifted.lo) = N3.frac (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P02AtanPositive.lo = N3.frac (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069e0c778efe598b
  have hBridge46 : q11EdgeS000G026082P02AtanPositive.hi = N3.frac (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20c4aca648fd1b86
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P02AtanShifted.hi) = q11EdgeS000G026082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P02AtanShifted.lo) = q11EdgeS000G026082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P02AtanValue_exact : atanI q11EdgeS000G026082P02AtanArgument = q11EdgeS000G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P02AtanArgument q11EdgeS000G026082P02AtanMagnitude q11EdgeS000G026082P02AtanPositive q11EdgeS000G026082P02AtanValue
    q11EdgeS000G026082P02AtanMagnitude_exact q11EdgeS000G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02AtanArgument = N3.frac (381226263647065595869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (381226263647065595869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381226263647065595869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P02AtanPositive.lo = N3.frac (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069e0c778efe598b
  have hBridge10 : q11EdgeS000G026082P02AtanPositive.hi = N3.frac (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20c4aca648fd1b86
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700262072003 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1393958734921140716477445582692097553116150890677801849218193016760964607287357924894245538887182565545113068807614465928425471259651933160390430212047386560112748749737951232 rfl
  have hInt13 : (4560268978293691784471818836212264186161963251050875884349889110286791107232244483358445450448439584550649938221787010300898043523159693601423856681448618052622822416888186807 : Int) * 1099511627776 < ((1700262072003 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1555038863732493494217437015179886523115821928602395219627304176756842329893613381600092487289224489632120744922904402043778355162536217441353240293221451839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P02AtanPositive.lo) = N3.frac (1700262072003) 1099511627776 := root129_rdn_cert (1700262072003 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700262072005 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1393958751681802559521359743787364993825093610920419131811608259259122345637332982411418065977814212799610689258863517823378952381751976192431114208934356665878453218101428223 rfl
  have hInt17 : (4560268978296373882178579137923282656939095758985588328625101815785424140759116619526113433370007321465659819109917049024893144913794609214200358660285099077779863828496562249 : Int) * 1099511627776 ≤ (1700262072005 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1555038846971831651173522854084619082406879208359777937033888934258684591543638324082919960198592842377623124471655350148824874040436174409312556296334481734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G026082P02AtanPositive.hi) = N3.frac (1700262072005) 1099511627776 := root129_rup_cert (1700262072005 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P02AtanValue.lo = N3.frac (1700262072003) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082P02AtanValue.hi = N3.frac (1700262072005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700262072003 : Int) * 1099511627776 = (1700262072003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P02AtanPositive.lo) = q11EdgeS000G026082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700262072005 : Int) * 1099511627776 = (1700262072005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P02AtanPositive.hi) = q11EdgeS000G026082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P02 : EV := ⟨⟨((-83084034451 : Rat) / 137438953472), ((-664672275605 : Rat) / 1099511627776)⟩, ⟨((1418283534651 : Rat) / 2199023255552), ((1418283534653 : Rat) / 2199023255552)⟩, ⟨((1700262072003 : Rat) / 1099511627776), ((1700262072005 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082P02AtU_exact : edge q11EdgeS000G026082P02U q11EdgeS000G026082Y = q11EdgeS000G026082P02 := by
  refine q11Edge082_exact q11EdgeS000G026082P02U q11EdgeS000G026082Y q11EdgeS000G026082P02LogArgument q11EdgeS000G026082P02AtanArgument q11EdgeS000G026082P02LogValue q11EdgeS000G026082P02AtanValue q11EdgeS000G026082P02
    q11EdgeS000G026082P02LogArgument_exact q11EdgeS000G026082P02AtanArgument_exact q11EdgeS000G026082P02LogValue_exact q11EdgeS000G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P02U = N3.frac (381226263647065595869) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (381226263647065595869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381226263647065595869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P02LogValue.lo = N3.frac (1418283534651) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P02LogValue.hi = N3.frac (1418283534653) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418283534651 : Int) * (2199023255552 : Int) = (1418283534651 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) = N3.frac (1418283534651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418283534653 : Int) * (2199023255552 : Int) = (1418283534653 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) = N3.frac (1418283534653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P02AtanValue.lo = N3.frac (1700262072003) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082P02AtanValue.hi = N3.frac (1700262072005) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418283534651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780739720901 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780739720901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (381226263647065595869 : Int) * (-780739720901 : Int) * (439986391328442609413191106560000 : Int) = (-297638486679941035686402318557969 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (-297638486679941035686402318557969) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1700262072003 : Int) * (343739368225345788604055552 : Int) = (24734149674145879146609375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.lo) = N3.frac (24734149674145879146609375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-297638486679941035686402318557969 : Int) * 343739368225345788604055552 + (24734149674145879146609375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-265978775097034310378742318557969 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.lo)) = N3.frac (-265978775097034310378742318557969) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418283534653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780739720899 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780739720899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (381226263647065595869 : Int) * (-780739720899 : Int) * (439986391328442609413191106560000 : Int) = (-297638486679178583159108187366231 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (-297638486679178583159108187366231) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1700262072005 : Int) * (343739368225345788604055552 : Int) = (24734149674174973661015625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.hi) = N3.frac (24734149674174973661015625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-297638486679178583159108187366231 : Int) * 343739368225345788604055552 + (24734149674174973661015625 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-265978775096234616873008187366231 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.hi)) = N3.frac (-265978775096234616873008187366231) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-664672275608 : Int) * 439986391328442609413191106560000 ≤ (-265978775097034310378742318557969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21140378642676584893988581933056 rfl
  have hInt80 : (-265978775097034310378742318557969 : Int) * 1099511627776 < ((-664672275608 : Int)+1) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418846012685766024519202524626943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.lo))) = N3.frac (-664672275608) 1099511627776 := root129_rdn_cert (-664672275608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-664672275605 : Int)-1) * 439986391328442609413191106560000 < (-265978775096234616873008187366231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20439904197421942576589511327743 rfl
  have hInt84 : (-265978775096234616873008187366231 : Int) * 1099511627776 ≤ (-664672275605 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419546487131020666836601595232256 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.hi))) = N3.frac (-664672275605) 1099511627776 := root129_rup_cert (-664672275605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P02.g.lo = N3.frac (-83084034451) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-664672275608 : Int) * 137438953472 = (-83084034451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.lo))) = q11EdgeS000G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P02.g.hi = N3.frac (-664672275605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-664672275605 : Int) * 1099511627776 = (-664672275605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P02AtanValue.hi))) = q11EdgeS000G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P02.l.lo = N3.frac (1418283534651) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418283534651 : Int) * 2199023255552 = (1418283534651 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.lo) = q11EdgeS000G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P02.l.hi = N3.frac (1418283534653) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418283534653 : Int) * 2199023255552 = (1418283534653 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P02LogValue.hi) = q11EdgeS000G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P02.a.lo = N3.frac (1700262072003) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700262072003 : Int) * 1099511627776 = (1700262072003 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082P02AtanValue.lo = q11EdgeS000G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P02.a.hi = N3.frac (1700262072005) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700262072005 : Int) * 1099511627776 = (1700262072005 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082P02AtanValue.hi = q11EdgeS000G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P02_exact : edge (q11EdgeS000G026082X - pinnedEdge 2) q11EdgeS000G026082Y = q11EdgeS000G026082P02 := by
  rw [q11EdgeS000G026082P02U_exact]
  exact q11EdgeS000G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
