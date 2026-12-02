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
def q11EdgeS000G026082P08U : Rat := ((231164279235037292119 : Rat) / 200082645882704405000)
def q11EdgeS000G026082P08LogArgument : Rat := ((53523604648952327448944563088632139510161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082P08AtanArgument : Rat := ((231164279235037292119 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082P08U_exact : q11EdgeS000G026082X - pinnedEdge 8 = q11EdgeS000G026082P08U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (40 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (231164279235037292119 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 8) = N3.frac (231164279235037292119) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P08U = N3.frac (231164279235037292119) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (231164279235037292119 : Int) * 200082645882704405000 = (231164279235037292119 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 8) = q11EdgeS000G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P08LogArgument_exact : q11EdgeS000G026082P08U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P08LogArgument := by
  have hBridge1 : q11EdgeS000G026082P08U = N3.frac (231164279235037292119) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231164279235037292119 : Int) * (231164279235037292119 : Int) * (40033065183423689990269516606404025000000 : Int) = (53436923994254293396844563088632139510161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082P08U * q11EdgeS000G026082P08U) = N3.frac (53436923994254293396844563088632139510161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08U ^ 2) = (q11EdgeS000G026082P08U * q11EdgeS000G026082P08U) := pow_two q11EdgeS000G026082P08U
  have hBridge8 : (q11EdgeS000G026082P08U ^ 2) = N3.frac (53436923994254293396844563088632139510161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53436923994254293396844563088632139510161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P08U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P08LogArgument = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 = (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P08U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P08AtanArgument_exact : q11EdgeS000G026082P08U / q11EdgeS000G026082Y = q11EdgeS000G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P08U = N3.frac (231164279235037292119) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (231164279235037292119 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (231164279235037292119 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P08U / q11EdgeS000G026082Y) = N3.frac (231164279235037292119) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P08AtanArgument = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231164279235037292119 : Int) * 9310244610000000000 = (231164279235037292119 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P08U / q11EdgeS000G026082Y) = q11EdgeS000G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P08LogK : Int := 1
def q11EdgeS000G026082P08LogDown : Rat := ((91876904445 : Rat) / 137438953472)
def q11EdgeS000G026082P08LogUp : Rat := ((735015235561 : Rat) / 1099511627776)
def q11EdgeS000G026082P08LogY : Rat := ((-45562049027 : Rat) / 229315857917)
theorem q11EdgeS000G026082P08LogK_exact : logRed q11EdgeS000G026082P08LogArgument = q11EdgeS000G026082P08LogK := by
  have hBridge1 : q11EdgeS000G026082P08LogArgument = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17269020804664753030219608326958149620559 : Int) * 53523604648952327448944563088632139510161 + (23088420484128446239450982131537845338811 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P08LogArgument.num = (53523604648952327448944563088632139510161 : Int) ∧ q11EdgeS000G026082P08LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-17269020804664753030219608326958149620559) (23088420484128446239450982131537845338811) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53523604648952327448944563088632139510161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53523604648952327448944563088632139510161 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53523604648952327448944563088632139510161 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80066130366847379980539033212808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53523604648952327448944563088632139510161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P08LogArgument / pow2z (1 : Int)) = N3.frac (53523604648952327448944563088632139510161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80066130366847379980539033212808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80066130366847379980539033212808049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53523604648952327448944563088632139510161 : Int) * 3 ≤ (4 : Int) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159693707520532537575322443585335781469517 rfl
  have hBridge42 : (q11EdgeS000G026082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80066130366847379980539033212808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80066130366847379980539033212808049999999 rfl
  have hInt45 : (2 : Int) * 80066130366847379980539033212808050000000 ≤ (53523604648952327448944563088632139510161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438553213162222385755622840280318530483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53523604648952327448944563088632139510161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G026082P08LogDown_exact : rdn (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK) = q11EdgeS000G026082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogArgument = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80066130366847379980539033212808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53523604648952327448944563088632139510161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK) = N3.frac (53523604648952327448944563088632139510161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80066130366847379980539033212808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735015235560 : Int) * 80066130366847379980539033212808050000000 ≤ (53523604648952327448944563088632139510161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42658395448076382080277394272386401831936 rfl
  have hInt18 : (53523604648952327448944563088632139510161 : Int) * 1099511627776 < ((735015235560 : Int)+1) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37407734918770997900261638940421648168063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK)) = N3.frac (735015235560) 1099511627776 := root129_rdn_cert (735015235560 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P08LogDown = N3.frac (91876904445) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735015235560 : Int) * 137438953472 = (91876904445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK)) = q11EdgeS000G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P08LogUp_exact : rup (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK) = q11EdgeS000G026082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogArgument = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80066130366847379980539033212808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53523604648952327448944563088632139510161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (53523604648952327448944563088632139510161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK) = N3.frac (53523604648952327448944563088632139510161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80066130366847379980539033212808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735015235561 : Int)-1) * 80066130366847379980539033212808050000000 < (53523604648952327448944563088632139510161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42658395448076382080277394272386401831935 rfl
  have hInt18 : (53523604648952327448944563088632139510161 : Int) * 1099511627776 ≤ (735015235561 : Int) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37407734918770997900261638940421648168064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK)) = N3.frac (735015235561) 1099511627776 := root129_rup_cert (735015235561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P08LogUp = N3.frac (735015235561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735015235561 : Int) * 1099511627776 = (735015235561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P08LogArgument / pow2z q11EdgeS000G026082P08LogK)) = q11EdgeS000G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P08LogY_exact : logCoordinate q11EdgeS000G026082P08LogDown = q11EdgeS000G026082P08LogY := by
  have hBridge1 : q11EdgeS000G026082P08LogDown = N3.frac (91876904445) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91876904445 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45562049027 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P08LogDown - (1 : Rat)) = N3.frac (-45562049027) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91876904445 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229315857917 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P08LogDown + (1 : Rat)) = N3.frac (229315857917) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45562049027 : Int) * 137438953472 * (229315857917 : Int) = (-45562049027 : Int) * 137438953472 * (229315857917 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P08LogDown - (1 : Rat)) / (q11EdgeS000G026082P08LogDown + (1 : Rat))) = N3.frac (-45562049027) (229315857917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P08LogDown = ((q11EdgeS000G026082P08LogDown - (1 : Rat)) / (q11EdgeS000G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P08LogDown = N3.frac (-45562049027) (229315857917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt23 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45562049027 : Int) * 229315857917 = (-45562049027 : Int) * 229315857917 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P08LogDown = q11EdgeS000G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P08LogH0 : Rat := ((128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212 : Rat) / 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435)
def q11EdgeS000G026082P08LogH1 : Rat := ((822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713 : Rat) / 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915)
def q11EdgeS000G026082P08LogH2 : Rat := ((9427552339206017577079717829820066442888258498607232395917557247499552 : Rat) / 45805231817798015044725528252872818332262994370314350482884101565951235)
def q11EdgeS000G026082P08LogH3 : Rat := ((25676182441426412048400970045594085670806139709 : Rat) / 174211533589048003247030675509274234188319882223)
def q11EdgeS000G026082P08LogH4 : Rat := ((54284226583468710198940 : Rat) / 473271864229887584210001)
def q11EdgeS000G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P08LogP1 : Rat := ((2075900311538751646729 : Rat) / 52585762692209731578889)
def q11EdgeS000G026082P08LogP2 : Rat := ((4309362103446686143283239802291209216399441 : Rat) / 2765262437921396876936994849353559272830474321)
def q11EdgeS000G026082P08LogP3 : Rat := ((8945806133078265866344517473015771211040251224662011550985078489 : Rat) / 145413434342215920776906438898008947086549188477188414231378100209369)
def q11EdgeS000G026082P08LogP4 : Rat := ((18570601738622447284799571708711154173131464712529846580964034451217340457056065112481 : Rat) / 7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041)
def q11EdgeS000G026082P08LogP5 : Rat := ((38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649 : Rat) / 402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449)
def q11EdgeS000G026082P08LogP6 : Rat := ((80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121 : Rat) / 21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161)
theorem q11EdgeS000G026082P08LogH6_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 6 0 = q11EdgeS000G026082P08LogH6 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P08LogH5_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 5 1 = q11EdgeS000G026082P08LogH5 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52585762692209731578889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH6)) = q11EdgeS000G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 5 0 q11EdgeS000G026082P08LogH6 q11EdgeS000G026082P08LogH5 q11EdgeS000G026082P08LogH6_exact hBridge32
theorem q11EdgeS000G026082P08LogH4_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 4 2 = q11EdgeS000G026082P08LogH4 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH4 = N3.frac (54284226583468710198940) (473271864229887584210001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (1 : Int) * (52585762692209731578889 : Int) = (188718210139886513339 : Int) * 52585762692209731578889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH5) = N3.frac (188718210139886513339) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473271864229887584210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52585762692209731578889 + (188718210139886513339 : Int) * 9) * (473271864229887584210001 : Int) = (54284226583468710198940 : Int) * 9 * 52585762692209731578889 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH5)) = N3.frac (54284226583468710198940) (473271864229887584210001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473271864229887584210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473271864229887584210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54284226583468710198940 : Int) * 473271864229887584210001 = (54284226583468710198940 : Int) * 473271864229887584210001 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH5)) = q11EdgeS000G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 4 1 q11EdgeS000G026082P08LogH5 q11EdgeS000G026082P08LogH4 q11EdgeS000G026082P08LogH5_exact hBridge32
theorem q11EdgeS000G026082P08LogH3_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 3 3 = q11EdgeS000G026082P08LogH3 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH3 = N3.frac (25676182441426412048400970045594085670806139709) (174211533589048003247030675509274234188319882223) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH4 = N3.frac (54284226583468710198940) (473271864229887584210001) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473271864229887584210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24887361941292571892432953644182033455474268889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (54284226583468710198940 : Int) * (24887361941292571892432953644182033455474268889 : Int) = (112688642876262879424002343058864602190267260 : Int) * 52585762692209731578889 * 473271864229887584210001 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH4) = N3.frac (112688642876262879424002343058864602190267260) (24887361941292571892432953644182033455474268889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24887361941292571892432953644182033455474268889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174211533589048003247030675509274234188319882223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24887361941292571892432953644182033455474268889 + (112688642876262879424002343058864602190267260 : Int) * 7) * (174211533589048003247030675509274234188319882223 : Int) = (25676182441426412048400970045594085670806139709 : Int) * 7 * 24887361941292571892432953644182033455474268889 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH4)) = N3.frac (25676182441426412048400970045594085670806139709) (174211533589048003247030675509274234188319882223) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174211533589048003247030675509274234188319882223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174211533589048003247030675509274234188319882223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25676182441426412048400970045594085670806139709 : Int) * 174211533589048003247030675509274234188319882223 = (25676182441426412048400970045594085670806139709 : Int) * 174211533589048003247030675509274234188319882223 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH4)) = q11EdgeS000G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 3 2 q11EdgeS000G026082P08LogH4 q11EdgeS000G026082P08LogH3 q11EdgeS000G026082P08LogH4_exact hBridge32
theorem q11EdgeS000G026082P08LogH2_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 2 4 = q11EdgeS000G026082P08LogH2 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH2 = N3.frac (9427552339206017577079717829820066442888258498607232395917557247499552) (45805231817798015044725528252872818332262994370314350482884101565951235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH3 = N3.frac (25676182441426412048400970045594085670806139709) (174211533589048003247030675509274234188319882223) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174211533589048003247030675509274234188319882223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9161046363559603008945105650574563666452598874062870096576820313190247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (25676182441426412048400970045594085670806139709 : Int) * (9161046363559603008945105650574563666452598874062870096576820313190247 : Int) = (53301195129282913626922435849100555287131924908872459868147386861861 : Int) * 52585762692209731578889 * 174211533589048003247030675509274234188319882223 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH3) = N3.frac (53301195129282913626922435849100555287131924908872459868147386861861) (9161046363559603008945105650574563666452598874062870096576820313190247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9161046363559603008945105650574563666452598874062870096576820313190247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45805231817798015044725528252872818332262994370314350482884101565951235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9161046363559603008945105650574563666452598874062870096576820313190247 + (53301195129282913626922435849100555287131924908872459868147386861861 : Int) * 5) * (45805231817798015044725528252872818332262994370314350482884101565951235 : Int) = (9427552339206017577079717829820066442888258498607232395917557247499552 : Int) * 5 * 9161046363559603008945105650574563666452598874062870096576820313190247 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH3)) = N3.frac (9427552339206017577079717829820066442888258498607232395917557247499552) (45805231817798015044725528252872818332262994370314350482884101565951235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45805231817798015044725528252872818332262994370314350482884101565951235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45805231817798015044725528252872818332262994370314350482884101565951235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9427552339206017577079717829820066442888258498607232395917557247499552 : Int) * 45805231817798015044725528252872818332262994370314350482884101565951235 = (9427552339206017577079717829820066442888258498607232395917557247499552 : Int) * 45805231817798015044725528252872818332262994370314350482884101565951235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH3)) = q11EdgeS000G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 2 3 q11EdgeS000G026082P08LogH3 q11EdgeS000G026082P08LogH2 q11EdgeS000G026082P08LogH3_exact hBridge32
theorem q11EdgeS000G026082P08LogH1_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 1 5 = q11EdgeS000G026082P08LogH1 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH1 = N3.frac (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713) (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH2 = N3.frac (9427552339206017577079717829820066442888258498607232395917557247499552) (45805231817798015044725528252872818332262994370314350482884101565951235) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45805231817798015044725528252872818332262994370314350482884101565951235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (9427552339206017577079717829820066442888258498607232395917557247499552 : Int) * (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) = (19570658838005658728702330672753537670554622533381389494598207826734404033174184257689765408 : Int) * 52585762692209731578889 * 45805231817798015044725528252872818332262994370314350482884101565951235 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH2) = N3.frac (19570658838005658728702330672753537670554622533381389494598207826734404033174184257689765408) (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 + (19570658838005658728702330672753537670554622533381389494598207826734404033174184257689765408 : Int) * 3) * (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) = (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713 : Int) * 3 * 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH2)) = N3.frac (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713) (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713 : Int) * 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 = (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713 : Int) * 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH2)) = q11EdgeS000G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 1 4 q11EdgeS000G026082P08LogH2 q11EdgeS000G026082P08LogH1 q11EdgeS000G026082P08LogH2_exact hBridge32
theorem q11EdgeS000G026082P08LogH0_exact : hsum (q11EdgeS000G026082P08LogY ^ 2) 0 6 = q11EdgeS000G026082P08LogH0 := by
  have hBridge1 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt2 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge6 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge8 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P08LogH0 = N3.frac (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212) (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P08LogH1 = N3.frac (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713) (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915) := rfl
  have hInt19 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075900311538751646729 : Int) * (822471675648799326969070941421597488693797496909921118012175514414990081748556787550932924713 : Int) * (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) = (1707369207711141619275435661554410879038381150885921148575621143467215195226593042702379883764091605892352929713777 : Int) * 52585762692209731578889 * 2408703050432381004721105832246531853069728623129619185552731919764767033146147809879729477915 := rfl
  have hBridge23 : ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH1) = N3.frac (1707369207711141619275435661554410879038381150885921148575621143467215195226593042702379883764091605892352929713777) (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 + (1707369207711141619275435661554410879038381150885921148575621143467215195226593042702379883764091605892352929713777 : Int) * 1) * (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) = (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212 : Int) * 1 * 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH1)) = N3.frac (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212) (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212 : Int) * 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 = (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212 : Int) * 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P08LogY ^ 2) * q11EdgeS000G026082P08LogH1)) = q11EdgeS000G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 0 5 q11EdgeS000G026082P08LogH1 q11EdgeS000G026082P08LogH0 q11EdgeS000G026082P08LogH1_exact hBridge32
theorem q11EdgeS000G026082P08LogP0_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P08LogP0 := by
  have hBridge1 : q11EdgeS000G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P08LogP1_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P08LogP1 := by
  have hBridge1 : q11EdgeS000G026082P08LogP1 = N3.frac (2075900311538751646729) (52585762692209731578889) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2075900311538751646729 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 1 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP0 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2075900311538751646729 : Int) * 52585762692209731578889 = (2075900311538751646729 : Int) * 52585762692209731578889 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP0 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 0 q11EdgeS000G026082P08LogP0 q11EdgeS000G026082P08LogP1 q11EdgeS000G026082P08LogP0_exact hBridge19
theorem q11EdgeS000G026082P08LogP2_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P08LogP2 := by
  have hBridge1 : q11EdgeS000G026082P08LogP2 = N3.frac (4309362103446686143283239802291209216399441) (2765262437921396876936994849353559272830474321) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP1 = N3.frac (2075900311538751646729) (52585762692209731578889) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2765262437921396876936994849353559272830474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2075900311538751646729 : Int) * (2075900311538751646729 : Int) * (2765262437921396876936994849353559272830474321 : Int) = (4309362103446686143283239802291209216399441 : Int) * 52585762692209731578889 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP1 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (4309362103446686143283239802291209216399441) (2765262437921396876936994849353559272830474321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2765262437921396876936994849353559272830474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2765262437921396876936994849353559272830474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4309362103446686143283239802291209216399441 : Int) * 2765262437921396876936994849353559272830474321 = (4309362103446686143283239802291209216399441 : Int) * 2765262437921396876936994849353559272830474321 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP1 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 1 q11EdgeS000G026082P08LogP1 q11EdgeS000G026082P08LogP2 q11EdgeS000G026082P08LogP1_exact hBridge19
theorem q11EdgeS000G026082P08LogP3_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P08LogP3 := by
  have hBridge1 : q11EdgeS000G026082P08LogP3 = N3.frac (8945806133078265866344517473015771211040251224662011550985078489) (145413434342215920776906438898008947086549188477188414231378100209369) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP2 = N3.frac (4309362103446686143283239802291209216399441) (2765262437921396876936994849353559272830474321) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (2765262437921396876936994849353559272830474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145413434342215920776906438898008947086549188477188414231378100209369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4309362103446686143283239802291209216399441 : Int) * (2075900311538751646729 : Int) * (145413434342215920776906438898008947086549188477188414231378100209369 : Int) = (8945806133078265866344517473015771211040251224662011550985078489 : Int) * 2765262437921396876936994849353559272830474321 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP2 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (8945806133078265866344517473015771211040251224662011550985078489) (145413434342215920776906438898008947086549188477188414231378100209369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145413434342215920776906438898008947086549188477188414231378100209369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145413434342215920776906438898008947086549188477188414231378100209369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8945806133078265866344517473015771211040251224662011550985078489 : Int) * 145413434342215920776906438898008947086549188477188414231378100209369 = (8945806133078265866344517473015771211040251224662011550985078489 : Int) * 145413434342215920776906438898008947086549188477188414231378100209369 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP2 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 2 q11EdgeS000G026082P08LogP2 q11EdgeS000G026082P08LogP3 q11EdgeS000G026082P08LogP2_exact hBridge19
theorem q11EdgeS000G026082P08LogP4_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P08LogP4 := by
  have hBridge1 : q11EdgeS000G026082P08LogP4 = N3.frac (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481) (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP3 = N3.frac (8945806133078265866344517473015771211040251224662011550985078489) (145413434342215920776906438898008947086549188477188414231378100209369) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (145413434342215920776906438898008947086549188477188414231378100209369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8945806133078265866344517473015771211040251224662011550985078489 : Int) * (2075900311538751646729 : Int) * (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 : Int) = (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481 : Int) * 145413434342215920776906438898008947086549188477188414231378100209369 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP3 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481) (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481 : Int) * 7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 = (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481 : Int) * 7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP3 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 3 q11EdgeS000G026082P08LogP3 q11EdgeS000G026082P08LogP4 q11EdgeS000G026082P08LogP3_exact hBridge19
theorem q11EdgeS000G026082P08LogP5_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P08LogP5 := by
  have hBridge1 : q11EdgeS000G026082P08LogP5 = N3.frac (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649) (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP4 = N3.frac (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481) (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18570601738622447284799571708711154173131464712529846580964034451217340457056065112481 : Int) * (2075900311538751646729 : Int) * (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 : Int) = (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649 : Int) * 7646676350578987316574939149988990009745170232157521223976926729411958835384596221840411041 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP4 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649) (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649 : Int) * 402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 = (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649 : Int) * 402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP4 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 4 q11EdgeS000G026082P08LogP4 q11EdgeS000G026082P08LogP5 q11EdgeS000G026082P08LogP4_exact hBridge19
theorem q11EdgeS000G026082P08LogP6_exact : (q11EdgeS000G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P08LogP6 := by
  have hBridge1 : q11EdgeS000G026082P08LogP6 = N3.frac (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121) (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161) := rfl
  have hBridge2 : q11EdgeS000G026082P08LogP5 = N3.frac (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649) (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449) := rfl
  have hBridge3 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hInt4 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge8 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge10 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge9.trans hBridge8
  have hInt11 : (402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38550717934668421297527810397470050465954610065611011094684735242152895368312397701354346468417185360724649 : Int) * (2075900311538751646729 : Int) * (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 : Int) = (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121 : Int) * 402106307955678973335347735874873190332834579683088260296336529083590172671072506475003127504919015885013678113449 * 52585762692209731578889 := rfl
  have hBridge15 : (q11EdgeS000G026082P08LogP5 * (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121) (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121 : Int) * 21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 = (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121 : Int) * 21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 := rfl
  have hBridge19 : (q11EdgeS000G026082P08LogP5 * (q11EdgeS000G026082P08LogY ^ 2)) = q11EdgeS000G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08LogY ^ 2) 5 q11EdgeS000G026082P08LogP5 q11EdgeS000G026082P08LogP6 q11EdgeS000G026082P08LogP5_exact hBridge19
def q11EdgeS000G026082P08LogPositive : QI := ⟨((159658445919 : Rat) / 549755813888), ((79829223821 : Rat) / 274877906944)⟩
theorem q11EdgeS000G026082P08LogPositive_exact : logPos q11EdgeS000G026082P08LogArgument q11EdgeS000G026082P08LogK = q11EdgeS000G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P08LogArgument q11EdgeS000G026082P08LogK q11EdgeS000G026082P08LogDown q11EdgeS000G026082P08LogUp q11EdgeS000G026082P08LogY q11EdgeS000G026082P08LogH0 q11EdgeS000G026082P08LogP6 q11EdgeS000G026082P08LogPositive
    q11EdgeS000G026082P08LogDown_exact q11EdgeS000G026082P08LogUp_exact q11EdgeS000G026082P08LogY_exact q11EdgeS000G026082P08LogH0_exact q11EdgeS000G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08LogDown = N3.frac (91876904445) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G026082P08LogUp = N3.frac (735015235561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P08LogY = N3.frac (-45562049027) (229315857917) := rfl
  have hBridge7 : q11EdgeS000G026082P08LogH0 = N3.frac (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212) (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435) := rfl
  have hBridge8 : q11EdgeS000G026082P08LogP6 = N3.frac (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121) (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91876904445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91876904444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229315857917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229315857916 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45562049027 : Int) * 1 < (0 : Int) * 229315857917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45562049026 rfl
  have hBridge16 : q11EdgeS000G026082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P08LogY) = N3.frac (45562049027) (229315857917) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45562049027) (229315857917))
  have hInt18 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45562049027 : Int) * (128370856213750018219909972462139465833881273751058723141921627804798119586614432582328365047813581609671661535450212 : Int) * (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) = (-5848839244448845921657681432846218243634890032342945736948252685033858310442735750261831182121235604456325820250732657661543724 : Int) * 229315857917 * 126663487006038876600634536800585054954842892600172801993346006661330904391387839539625985164049490003779308605736435 := rfl
  have hBridge22 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0) = N3.frac (-5848839244448845921657681432846218243634890032342945736948252685033858310442735750261831182121235604456325820250732657661543724) (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5848839244448845921657681432846218243634890032342945736948252685033858310442735750261831182121235604456325820250732657661543724 : Int) * (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) = (-11697678488897691843315362865692436487269780064685891473896505370067716620885471500523662364242471208912651640501465315323087448 : Int) * 1 * 29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) = N3.frac (-11697678488897691843315362865692436487269780064685891473896505370067716620885471500523662364242471208912651640501465315323087448) (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4848899153950144398299099643356254376996793636390900723602962979395328232048207973448606945625862184641283386445086024894633690798698546968440750637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45562049027 : Int) * (80027447370620716223304810947894954083771547651077408260297503296953945855439418888270714182299995281474310247719475529490523121 : Int) * (4848899153950144398299099643356254376996793636390900723602962979395328232048207973448606945625862184641283386445086024894633690798698546968440750637 : Int) = (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 229315857917 * 21145066887197940536395562786927217603554276204857605829450069097444119922731510033795056068171490513750327284763547358028802881635378161 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) = N3.frac (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267) (4848899153950144398299099643356254376996793636390900723602962979395328232048207973448606945625862184641283386445086024894633690798698546968440750637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229315857917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45562049027 : Int) * (-45562049027 : Int) * (52585762692209731578889 : Int) = (2075900311538751646729 : Int) * 229315857917 * 229315857917 := rfl
  have hBridge37 : (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) = N3.frac (2075900311538751646729) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P08LogY ^ 2) = (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogY) := pow_two q11EdgeS000G026082P08LogY
  have hBridge39 : (q11EdgeS000G026082P08LogY ^ 2) = N3.frac (2075900311538751646729) (52585762692209731578889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52585762692209731578889 - (2075900311538751646729 : Int) * 1) * (52585762692209731578889 : Int) = (50509862380670979932160 : Int) * 1 * 52585762692209731578889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2)) = N3.frac (50509862380670979932160) (52585762692209731578889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4848899153950144398299099643356254376996793636390900723602962979395328232048207973448606945625862184641283386445086024894633690798698546968440750637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52585762692209731578889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4657481729366583358555518706796341514356297507614713052669227887357199908874783382614253153521894948317472717407438789462930571338440671910722273280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50509862380670979932160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 52585762692209731578889 * (4657481729366583358555518706796341514356297507614713052669227887357199908874783382614253153521894948317472717407438789462930571338440671910722273280 : Int) = (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 4848899153950144398299099643356254376996793636390900723602962979395328232048207973448606945625862184641283386445086024894633690798698546968440750637 * (50509862380670979932160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))) = N3.frac (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267) (4657481729366583358555518706796341514356297507614713052669227887357199908874783382614253153521894948317472717407438789462930571338440671910722273280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4657481729366583358555518706796341514356297507614713052669227887357199908874783382614253153521894948317472717407438789462930571338440671910722273280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * (2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 : Int) = (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 1 * 4657481729366583358555518706796341514356297507614713052669227887357199908874783382614253153521894948317472717407438789462930571338440671910722273280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2)))) = N3.frac (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267) (2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G026082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G026082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G026082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735015235561 : Int) * 137438953472 - (91876904445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735015235560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91876904445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (735015235560 : Int) = (1 : Int) * 1099511627776 * (91876904445 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) / q11EdgeS000G026082P08LogDown) = N3.frac (1) (735015235560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11697678488897691843315362865692436487269780064685891473896505370067716620885471500523662364242471208912651640501465315323087448 : Int) * 2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 - (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895) * (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) = (-19694937764822426773537468414152620200631924622818484235585463804347013325446136618217656820265503547631536024836332003647063044059570122999819702863 : Int) * 29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 * 2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) = N3.frac (-19694937764822426773537468414152620200631924622818484235585463804347013325446136618217656820265503547631536024836332003647063044059570122999819702863) (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19694937764822426773537468414152620200631924622818484235585463804347013325446136618217656820265503547631536024836332003647063044059570122999819702863 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440) * (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Int) = (1354448861311586462384919852946608646347011694486005900015527225687709688150966852505833600962520502974336812858535167200138338499543591327216953780743141200360673 : Int) * 48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogK : Rat) * L2.lo)) = N3.frac (1354448861311586462384919852946608646347011694486005900015527225687709688150966852505833600962520502974336812858535167200138338499543591327216953780743141200360673) (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11697678488897691843315362865692436487269780064685891473896505370067716620885471500523662364242471208912651640501465315323087448 : Int) * 2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 + (3646214480605883311988068076372956240410713119146055564527769622821509820826634258015780114822256600636401188347603259017373998770879053267 : Int) * 29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895) * (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) = (-19694937611681418588090369310653760992967762525568533231451130094180689166942724143499017983602738725096758798107482093047726165329862174622899465649 : Int) * 29045946189548586747529405393006070224498389610558516951553907242969093209536605170310467105200322786062967725257551699610105895 * 2328740864683291679277759353398170757178148753807356526334613943678599954437391691307126576760947474158736358703719394731465285669220335955361136640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) = N3.frac (-19694937611681418588090369310653760992967762525568533231451130094180689166942724143499017983602738725096758798107482093047726165329862174622899465649) (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735015235560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19694937611681418588090369310653760992967762525568533231451130094180689166942724143499017983602738725096758798107482093047726165329862174622899465649 : Int) * 735015235560 + (1 : Int) * 48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440) * (9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888 : Int) = (-3938987522322976902795088582441828699397681881247711983742811084798678030936324052030605154638270628605131047312719453172032198641774608709100233405 : Int) * 48903558158349125264832946421361585900741123829954487053026892817250599043185225517449658111979896957333463532778107289360770999053627055062583869440 * 735015235560 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) / q11EdgeS000G026082P08LogDown)) = N3.frac (-3938987522322976902795088582441828699397681881247711983742811084798678030936324052030605154638270628605131047312719453172032198641774608709100233405) (9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3938987522322976902795088582441828699397681881247711983742811084798678030936324052030605154638270628605131047312719453172032198641774608709100233405 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888) * (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Int) = (1354448875922596275656530976995015803187178564889418328182121683713029517883627456113190783094987356127883188742087206799007234448285045141120696269323237164321567 : Int) * 9780711631669825052966589284272317180148224765990897410605378563450119808637045103489931622395979391466692706555621457872154199810725411012516773888 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) / q11EdgeS000G026082P08LogDown)) + ((q11EdgeS000G026082P08LogK : Rat) * L2.hi)) = N3.frac (1354448875922596275656530976995015803187178564889418328182121683713029517883627456113190783094987356127883188742087206799007234448285045141120696269323237164321567) (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319316891838 : Int) * 4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 ≤ (1354448861311586462384919852946608646347011694486005900015527225687709688150966852505833600962520502974336812858535167200138338499543591327216953780743141200360673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996862019713741762745440705590296744077489811733109199790834819118053922632316417247509143621102020265368840062786206725897842738891495148376584155974128524853248 rfl
  have hInt115 : (1354448861311586462384919852946608646347011694486005900015527225687709688150966852505833600962520502974336812858535167200138338499543591327216953780743141200360673 : Int) * 1099511627776 < ((319316891838 : Int)+1) * 4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666944719935947460051280411559207526546778131644813530943693991120841402378481609547845519462918304187361675682196254188787501866900269593767415844025871475146751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogK : Rat) * L2.lo))) = N3.frac (319316891838) 1099511627776 := root129_rdn_cert (319316891838 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319316895284 : Int)-1) * 4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 < (1354448875922596275656530976995015803187178564889418328182121683713029517883627456113190783094987356127883188742087206799007234448285045141120696269323237164321567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157827167913324240574404162888092780198061553310245669218996158492482444105107003163827388391218895438595382755358228651573417280289243059330988444904522873044991 rfl
  have hInt119 : (1354448875922596275656530976995015803187178564889418328182121683713029517883627456113190783094987356127883188742087206799007234448285045141120696269323237164321567 : Int) * 1099511627776 ≤ (319316895284 : Int) * 4663806739649689222796721117149504270624267943377922730734528810238895325010798026795354663084020324452730515744982460914685344605791764742144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4505979571736364982222316954261411490426206390067677061515532651746412880905691023631527274692801429014135132989624232263111927325502521682813011555095477126955008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) / q11EdgeS000G026082P08LogDown)) + ((q11EdgeS000G026082P08LogK : Rat) * L2.hi))) = N3.frac (319316895284) 1099511627776 := root129_rup_cert (319316895284 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P08LogPositive.lo = N3.frac (159658445919) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G026082P08LogPositive.hi = N3.frac (79829223821) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319316891838 : Int) * 549755813888 = (159658445919 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogK : Rat) * L2.lo))) = q11EdgeS000G026082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319316895284 : Int) * 274877906944 = (79829223821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P08LogY * q11EdgeS000G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P08LogY) * q11EdgeS000G026082P08LogP6) / ((1 : Rat) - (q11EdgeS000G026082P08LogY ^ 2))))) + ((q11EdgeS000G026082P08LogUp - q11EdgeS000G026082P08LogDown) / q11EdgeS000G026082P08LogDown)) + ((q11EdgeS000G026082P08LogK : Rat) * L2.hi))) = q11EdgeS000G026082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P08LogValue : QI := ⟨((159658445919 : Rat) / 549755813888), ((79829223821 : Rat) / 274877906944)⟩
theorem q11EdgeS000G026082P08LogValue_exact : logI q11EdgeS000G026082P08LogArgument = q11EdgeS000G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P08LogArgument q11EdgeS000G026082P08LogK q11EdgeS000G026082P08LogPositive q11EdgeS000G026082P08LogValue q11EdgeS000G026082P08LogK_exact q11EdgeS000G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08LogArgument = N3.frac (53523604648952327448944563088632139510161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (53523604648952327448944563088632139510161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53523604648952327448944563088632139510160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P08LogPositive.lo = N3.frac (159658445919) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G026082P08LogPositive.hi = N3.frac (79829223821) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G026082P08LogValue.lo = N3.frac (159658445919) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G026082P08LogValue.hi = N3.frac (79829223821) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159658445919 : Int) * 549755813888 = (159658445919 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G026082P08LogPositive.lo = q11EdgeS000G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79829223821 : Int) * 274877906944 = (79829223821 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G026082P08LogPositive.hi = q11EdgeS000G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P08AtanMagnitude : Rat := ((231164279235037292119 : Rat) / 9310244610000000000)
def q11EdgeS000G026082P08AtanReduced : Rat := ((9310244610000000000 : Rat) / 231164279235037292119)
def q11EdgeS000G026082P08AtanRatio : Rat := ((9310244610000000000 : Rat) / 231164279235037292119)
def q11EdgeS000G026082P08AtanDown : Rat := ((44283321973 : Rat) / 1099511627776)
def q11EdgeS000G026082P08AtanUp : Rat := ((22141660987 : Rat) / 549755813888)
def q11EdgeS000G026082P08AtanIndex : Nat := 0
theorem q11EdgeS000G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P08AtanArgument = q11EdgeS000G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P08AtanArgument = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (231164279235037292119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231164279235037292119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P08AtanMagnitude = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (231164279235037292119 : Int) * 9310244610000000000 = (231164279235037292119 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P08AtanArgument = q11EdgeS000G026082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P08AtanMagnitude = q11EdgeS000G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P08AtanMagnitude = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (231164279235037292119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221854034625037292118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (231164279235037292119 : Int) = (9310244610000000000 : Int) * 1 * (231164279235037292119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P08AtanMagnitude) = N3.frac (9310244610000000000) (231164279235037292119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P08AtanReduced = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hInt14 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 231164279235037292119 = (9310244610000000000 : Int) * 231164279235037292119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P08AtanMagnitude) = q11EdgeS000G026082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P08AtanIndex_exact : atIdx q11EdgeS000G026082P08AtanReduced = q11EdgeS000G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P08AtanReduced = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (231164279235037292119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231164279235037292118 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 231164279235037292119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156682322355037292118 rfl
  have hBridge13 : q11EdgeS000G026082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P08AtanIndex]
theorem q11EdgeS000G026082P08AtanRatio_exact : (q11EdgeS000G026082P08AtanReduced - (q11EdgeS000G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P08AtanReduced * ((q11EdgeS000G026082P08AtanIndex : Rat) / 4)) = q11EdgeS000G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P08AtanReduced = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 231164279235037292119) * (231164279235037292119 : Int) = (9310244610000000000 : Int) * 231164279235037292119 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P08AtanReduced - ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (231164279235037292119) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231164279235037292119 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P08AtanReduced * ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P08AtanReduced * ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (231164279235037292119 : Int) = (9310244610000000000 : Int) * 231164279235037292119 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P08AtanReduced - ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P08AtanReduced * ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (231164279235037292119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P08AtanRatio = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hInt35 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (231164279235037292119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 231164279235037292119 = (9310244610000000000 : Int) * 231164279235037292119 := rfl
  have hBridge38 : ((q11EdgeS000G026082P08AtanReduced - ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P08AtanReduced * ((q11EdgeS000G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P08AtanDown_exact : rdn q11EdgeS000G026082P08AtanRatio = q11EdgeS000G026082P08AtanDown := by
  have hBridge1 : q11EdgeS000G026082P08AtanRatio = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hInt2 : 0 < (231164279235037292119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44283321973 : Int) * 231164279235037292119 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112195737792267569213 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((44283321973 : Int)+1) * 231164279235037292119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118968541442769722905 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P08AtanRatio) = N3.frac (44283321973) 1099511627776 := root129_rdn_cert (44283321973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44283321973 : Int) * 1099511627776 = (44283321973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P08AtanRatio) = q11EdgeS000G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P08AtanUp_exact : rup q11EdgeS000G026082P08AtanRatio = q11EdgeS000G026082P08AtanUp := by
  have hBridge1 : q11EdgeS000G026082P08AtanRatio = N3.frac (9310244610000000000) (231164279235037292119) := rfl
  have hInt2 : 0 < (231164279235037292119 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44283321974 : Int)-1) * 231164279235037292119 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112195737792267569212 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (44283321974 : Int) * 231164279235037292119 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118968541442769722906 rfl
  have hBridge5 : (rup q11EdgeS000G026082P08AtanRatio) = N3.frac (44283321974) 1099511627776 := root129_rup_cert (44283321974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P08AtanUp = N3.frac (22141660987) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44283321974 : Int) * 549755813888 = (22141660987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P08AtanRatio) = q11EdgeS000G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P08AtanH0 : Rat := ((812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G026082P08AtanH1 : Rat := ((224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G026082P08AtanH2 : Rat := ((111182556539429859420173244534027886420397272196644073279033876551019152583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G026082P08AtanH3 : Rat := ((13136941729213691608138392662772010574042562752909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G026082P08AtanH4 : Rat := ((1207321354756021950932125 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P08AtanP1 : Rat := ((1961012604964384612729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P08AtanP2 : Rat := ((3845570436829201578260493353900463308827441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P08AtanP3 : Rat := ((7541212099900459046669140785026062578631932911763589615873096489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P08AtanP4 : Rat := ((14788411984614736246373762354457907058552499918916494836754499379543809384754314608481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P08AtanP5 : Rat := ((29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P08AtanP6 : Rat := ((56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P08AtanH6_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 6 0 = q11EdgeS000G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P08AtanH5_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 5 1 = q11EdgeS000G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1961012604964384612729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH6)) = q11EdgeS000G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 5 0 q11EdgeS000G026082P08AtanH6 q11EdgeS000G026082P08AtanH5 q11EdgeS000G026082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ded8ffb854ac75eb : q11EdgeS000G026082P08AtanH4 = N3.frac (1207321354756021950932125) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanH4_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 4 2 = q11EdgeS000G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH4 = N3.frac (1207321354756021950932125) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded8ffb854ac75eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1961012604964384612729 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-178273873178580419339 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH5) = N3.frac (-178273873178580419339) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-178273873178580419339 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207321354756021950932125 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH5)) = N3.frac (1207321354756021950932125) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207321354756021950932125 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207321354756021950932125 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH5)) = q11EdgeS000G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 4 1 q11EdgeS000G026082P08AtanH5 q11EdgeS000G026082P08AtanH4 q11EdgeS000G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4aa0e76c775dbfc6 : q11EdgeS000G026082P08AtanH3 = N3.frac (13136941729213691608138392662772010574042562752909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanH3_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 3 3 = q11EdgeS000G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH3 = N3.frac (13136941729213691608138392662772010574042562752909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4aa0e76c775dbfc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH4 = N3.frac (1207321354756021950932125) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded8ffb854ac75eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1961012604964384612729 : Int) * (1207321354756021950932125 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2367572394919236527824404524933800408690019125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH4) = N3.frac (-2367572394919236527824404524933800408690019125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2367572394919236527824404524933800408690019125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13136941729213691608138392662772010574042562752909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH4)) = N3.frac (13136941729213691608138392662772010574042562752909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13136941729213691608138392662772010574042562752909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13136941729213691608138392662772010574042562752909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH4)) = q11EdgeS000G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 3 2 q11EdgeS000G026082P08AtanH4 q11EdgeS000G026082P08AtanH3 q11EdgeS000G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcf0d1e3cb3cf381 : q11EdgeS000G026082P08AtanH2 = N3.frac (111182556539429859420173244534027886420397272196644073279033876551019152583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanH2_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 2 4 = q11EdgeS000G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH2 = N3.frac (111182556539429859420173244534027886420397272196644073279033876551019152583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf0d1e3cb3cf381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH3 = N3.frac (13136941729213691608138392662772010574042562752909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4aa0e76c775dbfc6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1961012604964384612729 : Int) * (13136941729213691608138392662772010574042562752909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-25761708321670668714899602555196015346842661303984216525462826083178661 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH3) = N3.frac (-25761708321670668714899602555196015346842661303984216525462826083178661) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-25761708321670668714899602555196015346842661303984216525462826083178661 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111182556539429859420173244534027886420397272196644073279033876551019152583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH3)) = N3.frac (111182556539429859420173244534027886420397272196644073279033876551019152583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111182556539429859420173244534027886420397272196644073279033876551019152583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111182556539429859420173244534027886420397272196644073279033876551019152583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH3)) = q11EdgeS000G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 2 3 q11EdgeS000G026082P08AtanH3 q11EdgeS000G026082P08AtanH2 q11EdgeS000G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5cb3845e73284697 : q11EdgeS000G026082P08AtanH1 = N3.frac (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanH1_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 1 5 = q11EdgeS000G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH1 = N3.frac (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5cb3845e73284697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH2 = N3.frac (111182556539429859420173244534027886420397272196644073279033876551019152583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf0d1e3cb3cf381
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1961012604964384612729 : Int) * (111182556539429859420173244534027886420397272196644073279033876551019152583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-218030394825987324027406075790185479077915392772859015635773634602182789453588355806018215029007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH2) = N3.frac (-218030394825987324027406075790185479077915392772859015635773634602182789453588355806018215029007) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-218030394825987324027406075790185479077915392772859015635773634602182789453588355806018215029007 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH2)) = N3.frac (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH2)) = q11EdgeS000G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 1 4 q11EdgeS000G026082P08AtanH2 q11EdgeS000G026082P08AtanH1 q11EdgeS000G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ef4e286052f8c62 : q11EdgeS000G026082P08AtanH0 = N3.frac (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanH0_exact : hsum (-q11EdgeS000G026082P08AtanDown ^ 2) 0 6 = q11EdgeS000G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge8 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (-1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P08AtanH0 = N3.frac (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ef4e286052f8c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P08AtanH1 = N3.frac (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5cb3845e73284697
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1961012604964384612729 : Int) * (224060608376869571327449873072012786554206059454675681828803595186730888417513669396605000913311473 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-439385677303029814474557707098384262371673068493406527811840176750457783364420276295097513322543962843974268190057539817 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH1) = N3.frac (-439385677303029814474557707098384262371673068493406527811840176750457783364420276295097513322543962843974268190057539817) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-439385677303029814474557707098384262371673068493406527811840176750457783364420276295097513322543962843974268190057539817 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH1)) = N3.frac (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P08AtanDown ^ 2)) * q11EdgeS000G026082P08AtanH1)) = q11EdgeS000G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P08AtanDown ^ 2) 0 5 q11EdgeS000G026082P08AtanH1 q11EdgeS000G026082P08AtanH0 q11EdgeS000G026082P08AtanH1_exact hBridge33
theorem q11EdgeS000G026082P08AtanP0_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_74967eb4fd43faf8 : q11EdgeS000G026082P08AtanP1 = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP1_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP1 = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74967eb4fd43faf8
  have hBridge2 : q11EdgeS000G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP0 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1961012604964384612729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1961012604964384612729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP0 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 0 q11EdgeS000G026082P08AtanP0 q11EdgeS000G026082P08AtanP1 q11EdgeS000G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54715c54d4ca5d52 : q11EdgeS000G026082P08AtanP2 = N3.frac (3845570436829201578260493353900463308827441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP2_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP2 = N3.frac (3845570436829201578260493353900463308827441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54715c54d4ca5d52
  have hBridge2 : q11EdgeS000G026082P08AtanP1 = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74967eb4fd43faf8
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1961012604964384612729 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3845570436829201578260493353900463308827441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP1 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (3845570436829201578260493353900463308827441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3845570436829201578260493353900463308827441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3845570436829201578260493353900463308827441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP1 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 1 q11EdgeS000G026082P08AtanP1 q11EdgeS000G026082P08AtanP2 q11EdgeS000G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c2e8e112a2bac20 : q11EdgeS000G026082P08AtanP3 = N3.frac (7541212099900459046669140785026062578631932911763589615873096489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP3_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP3 = N3.frac (7541212099900459046669140785026062578631932911763589615873096489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c2e8e112a2bac20
  have hBridge2 : q11EdgeS000G026082P08AtanP2 = N3.frac (3845570436829201578260493353900463308827441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54715c54d4ca5d52
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3845570436829201578260493353900463308827441 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7541212099900459046669140785026062578631932911763589615873096489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP2 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (7541212099900459046669140785026062578631932911763589615873096489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7541212099900459046669140785026062578631932911763589615873096489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7541212099900459046669140785026062578631932911763589615873096489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP2 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 2 q11EdgeS000G026082P08AtanP2 q11EdgeS000G026082P08AtanP3 q11EdgeS000G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ac60742d670c3e8 : q11EdgeS000G026082P08AtanP4 = N3.frac (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP4_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP4 = N3.frac (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ac60742d670c3e8
  have hBridge2 : q11EdgeS000G026082P08AtanP3 = N3.frac (7541212099900459046669140785026062578631932911763589615873096489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c2e8e112a2bac20
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7541212099900459046669140785026062578631932911763589615873096489 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP3 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP3 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 3 q11EdgeS000G026082P08AtanP3 q11EdgeS000G026082P08AtanP4 q11EdgeS000G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a690ade270a8ec01 : q11EdgeS000G026082P08AtanP5 = N3.frac (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP5_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP5 = N3.frac (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a690ade270a8ec01
  have hBridge2 : q11EdgeS000G026082P08AtanP4 = N3.frac (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ac60742d670c3e8
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14788411984614736246373762354457907058552499918916494836754499379543809384754314608481 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP4 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP4 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 4 q11EdgeS000G026082P08AtanP4 q11EdgeS000G026082P08AtanP5 q11EdgeS000G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7af71713ce24d093 : q11EdgeS000G026082P08AtanP6 = N3.frac (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanP6_exact : (q11EdgeS000G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P08AtanP6 = N3.frac (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7af71713ce24d093
  have hBridge2 : q11EdgeS000G026082P08AtanP5 = N3.frac (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a690ade270a8ec01
  have hBridge3 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44283321973 : Int) * (44283321973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1961012604964384612729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P08AtanDown ^ 2) = (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanDown) := pow_two q11EdgeS000G026082P08AtanDown
  have hBridge10 : (q11EdgeS000G026082P08AtanDown ^ 2) = N3.frac (1961012604964384612729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29000262309235868827934181993218311268072586262098252559995583511429205933066323788818251745035776443954649 : Int) * (1961012604964384612729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P08AtanP5 * (q11EdgeS000G026082P08AtanDown ^ 2)) = N3.frac (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P08AtanP5 * (q11EdgeS000G026082P08AtanDown ^ 2)) = q11EdgeS000G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P08AtanDown ^ 2) 5 q11EdgeS000G026082P08AtanP5 q11EdgeS000G026082P08AtanP6 q11EdgeS000G026082P08AtanP5_exact hBridge19
def q11EdgeS000G026082P08AtanSeries : QI := ⟨((565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Rat) / (4095 * 2 ^ 520)), ((565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G026082P08AtanShifted : QI := ⟨((565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Rat) / (4095 * 2 ^ 520)), ((565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G026082P08AtanPositive : QI := ⟨((410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Rat) / (78105926513671875 * 2 ^ 520)), ((410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G026082P08AtanValue : QI := ⟨((1682849425091 : Rat) / 1099511627776), ((1682849425093 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33b7f695581032b8 : q11EdgeS000G026082P08AtanSeries.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef5be66c7444abd2 : q11EdgeS000G026082P08AtanSeries.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanSeries_exact : atser q11EdgeS000G026082P08AtanRatio = q11EdgeS000G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P08AtanRatio q11EdgeS000G026082P08AtanDown q11EdgeS000G026082P08AtanUp q11EdgeS000G026082P08AtanH0 q11EdgeS000G026082P08AtanP6 q11EdgeS000G026082P08AtanSeries
    q11EdgeS000G026082P08AtanDown_exact q11EdgeS000G026082P08AtanUp_exact q11EdgeS000G026082P08AtanH0_exact q11EdgeS000G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08AtanDown = N3.frac (44283321973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P08AtanUp = N3.frac (22141660987) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P08AtanH0 = N3.frac (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ef4e286052f8c62
  have hBridge7 : q11EdgeS000G026082P08AtanP6 = N3.frac (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7af71713ce24d093
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44283321973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44283321973 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (44283321973 : Int) * (812969325920073175927139981473850356151485651672712000013845857133553543151940556032043188769920872939465524903225402873623 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (36000982413891374913302212588647770401476960275312431514713916549437310413032332902523615833340023834111574777822980181645286738018179 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) = N3.frac (36000982413891374913302212588647770401476960275312431514713916549437310413032332902523615833340023834111574777822980181645286738018179) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44283321973 : Int) * (56869879935685091116601486770674100158916810863463478761161674436266224531074674026877781699811361727224522007549020949104127121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) = N3.frac (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat)) = N3.frac (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((36000982413891374913302212588647770401476960275312431514713916549437310413032332902523615833340023834111574777822980181645286738018179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) - ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat))) = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((36000982413891374913302212588647770401476960275312431514713916549437310413032332902523615833340023834111574777822980181645286738018179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2518387203757795422252305724196261191589363602389097371907169596568980488854690733638249262932753764730252907721317631270100107202364529733 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (565792723231391260342192028106258474550777806543266068104172973802095475555241447141929325115593238798626668392714951188473441764815239368060873691136157321447 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) + ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat))) = N3.frac (565792723231391260342192028106258474550777806543266068104172973802095475555241447141929325115593238798626668392714951188473441764815239368060873691136157321447) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22141660987 : Int) * 1099511627776 - (44283321973 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P08AtanUp - q11EdgeS000G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((565792723231391260342192028106258474550777806543266068104172973802095475555241447141929325115593238798626668392714951188473441764815239368060873691136157321447 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) + ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P08AtanUp - q11EdgeS000G026082P08AtanDown)) = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P08AtanSeries.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33b7f695581032b8
  have hBridge52 : q11EdgeS000G026082P08AtanSeries.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef5be66c7444abd2
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) - ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat))) = q11EdgeS000G026082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanH0) + ((q11EdgeS000G026082P08AtanDown * q11EdgeS000G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P08AtanUp - q11EdgeS000G026082P08AtanDown)) = q11EdgeS000G026082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7a100e73f846fab : q11EdgeS000G026082P08AtanShifted.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d39ab5b8a9e69780 : q11EdgeS000G026082P08AtanShifted.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanShifted_exact : atanS q11EdgeS000G026082P08AtanReduced = q11EdgeS000G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P08AtanReduced q11EdgeS000G026082P08AtanRatio q11EdgeS000G026082P08AtanIndex q11EdgeS000G026082P08AtanSeries q11EdgeS000G026082P08AtanShifted
    q11EdgeS000G026082P08AtanIndex_exact q11EdgeS000G026082P08AtanRatio_exact q11EdgeS000G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08AtanSeries.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33b7f695581032b8
  have hBridge5 : q11EdgeS000G026082P08AtanSeries.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef5be66c7444abd2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P08AtanSeries.lo) = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P08AtanSeries.hi) = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P08AtanShifted.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a100e73f846fab
  have hBridge17 : q11EdgeS000G026082P08AtanShifted.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d39ab5b8a9e69780
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P08AtanSeries.lo) = q11EdgeS000G026082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P08AtanSeries.hi) = q11EdgeS000G026082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cc89328c75b84ec : q11EdgeS000G026082P08AtanPositive.lo = N3.frac (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29925add61f092b8 : q11EdgeS000G026082P08AtanPositive.hi = N3.frac (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P08AtanPositive_exact : atanP q11EdgeS000G026082P08AtanMagnitude = q11EdgeS000G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P08AtanMagnitude q11EdgeS000G026082P08AtanReduced q11EdgeS000G026082P08AtanShifted q11EdgeS000G026082P08AtanPositive
    q11EdgeS000G026082P08AtanReduced_exact q11EdgeS000G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08AtanMagnitude = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (231164279235037292119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221854034625037292118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P08AtanShifted.lo = N3.frac (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a100e73f846fab
  have hBridge24 : q11EdgeS000G026082P08AtanShifted.hi = N3.frac (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d39ab5b8a9e69780
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (565792723244174820655736016293766115206780822565306577498386030664863723304907344412396265329985892290671668014614442471415601885572098828467559219465415592167 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P08AtanShifted.hi) = N3.frac (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (565792723231391258755608089738847358531825200299621517402873904296964131253724601303471617137138076606529632745080079408414109900385131667897806153646503589657 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P08AtanShifted.lo) = N3.frac (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P08AtanPositive.lo = N3.frac (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc89328c75b84ec
  have hBridge46 : q11EdgeS000G026082P08AtanPositive.hi = N3.frac (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29925add61f092b8
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P08AtanShifted.hi) = q11EdgeS000G026082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P08AtanShifted.lo) = q11EdgeS000G026082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P08AtanValue_exact : atanI q11EdgeS000G026082P08AtanArgument = q11EdgeS000G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P08AtanArgument q11EdgeS000G026082P08AtanMagnitude q11EdgeS000G026082P08AtanPositive q11EdgeS000G026082P08AtanValue
    q11EdgeS000G026082P08AtanMagnitude_exact q11EdgeS000G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08AtanArgument = N3.frac (231164279235037292119) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (231164279235037292119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231164279235037292119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P08AtanPositive.lo = N3.frac (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc89328c75b84ec
  have hBridge10 : q11EdgeS000G026082P08AtanPositive.hi = N3.frac (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29925add61f092b8
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1682849425091 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68921600757559064669880514035208527930318381674479067738415102400969663450108786320106191016120533331085226977367732765651326523210442700659603199385202123646613522703450112 rfl
  have hInt13 : (410324232564295018388956693025232580803017668940451302738458713310271455754903960509423094634183928714279778301610927921741543644224942518794058533839072947394893701606312437 : Int) * 1099511627776 < ((1682849425091 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199169090029134954484199722134971842636224601896447938520266460646103694475434059724833629545371017139572392452679437050003566787897570990408003210184692276353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P08AtanPositive.lo) = N3.frac (1682849425091) 1099511627776 := root129_rdn_cert (1682849425091 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1682849425093 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68921635504480018913161216857725903938962606563499305802375081050923751875879369772417620347445087123807538012631702470726064001697244784254558806813012496898041201645584383 rfl
  have hInt17 : (410324232564538845483423976132999797936197959767177850421360247777074370969058367300582469758788751245364730457502460897311870696781118751031393537080917337187168684337755659 : Int) * 1099511627776 ≤ (1682849425093 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199169055282214000240919019312454466627580377007427700456306481996149606049663476272522200214046463346850081417415467344928829309410768906813047602756881903101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G026082P08AtanPositive.hi) = N3.frac (1682849425093) 1099511627776 := root129_rup_cert (1682849425093 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P08AtanValue.lo = N3.frac (1682849425091) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082P08AtanValue.hi = N3.frac (1682849425093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682849425091 : Int) * 1099511627776 = (1682849425091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P08AtanPositive.lo) = q11EdgeS000G026082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682849425093 : Int) * 1099511627776 = (1682849425093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P08AtanPositive.hi) = q11EdgeS000G026082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P08 : EV := ⟨⟨((-503773684849 : Rat) / 549755813888), ((-1007547367707 : Rat) / 1099511627776)⟩, ⟨((159658445919 : Rat) / 1099511627776), ((79829223821 : Rat) / 549755813888)⟩, ⟨((1682849425091 : Rat) / 1099511627776), ((1682849425093 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082P08AtU_exact : edge q11EdgeS000G026082P08U q11EdgeS000G026082Y = q11EdgeS000G026082P08 := by
  refine q11Edge082_exact q11EdgeS000G026082P08U q11EdgeS000G026082Y q11EdgeS000G026082P08LogArgument q11EdgeS000G026082P08AtanArgument q11EdgeS000G026082P08LogValue q11EdgeS000G026082P08AtanValue q11EdgeS000G026082P08
    q11EdgeS000G026082P08LogArgument_exact q11EdgeS000G026082P08AtanArgument_exact q11EdgeS000G026082P08LogValue_exact q11EdgeS000G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P08U = N3.frac (231164279235037292119) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (231164279235037292119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231164279235037292119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P08LogValue.lo = N3.frac (159658445919) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G026082P08LogValue.hi = N3.frac (79829223821) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159658445919 : Int) * (1099511627776 : Int) = (159658445919 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) = N3.frac (159658445919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79829223821 : Int) * (549755813888 : Int) = (79829223821 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) = N3.frac (79829223821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P08AtanValue.lo = N3.frac (1682849425091) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082P08AtanValue.hi = N3.frac (1682849425093) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159658445919 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939853181857 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939853181857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231164279235037292119 : Int) * (-939853181857 : Int) * (219993195664221304706595553280000 : Int) = (-217260483370729832956095339884983 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (-217260483370729832956095339884983) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1682849425091 : Int) * (343739368225345788604055552 : Int) = (24480843420929814858609375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.lo) = N3.frac (24480843420929814858609375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-217260483370729832956095339884983 : Int) * 343739368225345788604055552 + (24480843420929814858609375 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (-201592743581334751446585339884983 : Int) * 219993195664221304706595553280000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.lo)) = N3.frac (-201592743581334751446585339884983) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79829223821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469926590067 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469926590067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (231164279235037292119 : Int) * (-469926590067 : Int) * (109996597832110652353297776640000 : Int) = (-108630241486216889917063042781973 : Int) * 200082645882704405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108630241486216889917063042781973) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1682849425093 : Int) * (343739368225345788604055552 : Int) = (24480843420958909373015625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.hi) = N3.frac (24480843420958909373015625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108630241486216889917063042781973 : Int) * 343739368225345788604055552 + (24480843420958909373015625 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (-100796371591510038917698042781973 : Int) * 109996597832110652353297776640000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.hi)) = N3.frac (-100796371591510038917698042781973) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1007547369698 : Int) * 219993195664221304706595553280000 ≤ (-201592743581334751446585339884983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485150712719565731141561352192 rfl
  have hInt80 : (-201592743581334751446585339884983 : Int) * 1099511627776 < ((-1007547369698 : Int)+1) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219508044951501738975453991927807 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.lo))) = N3.frac (-1007547369698) 1099511627776 := root129_rdn_cert (-1007547369698 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1007547367707 : Int)-1) * 109996597832110652353297776640000 < (-100796371591510038917698042781973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82820464108586172664512042237951 rfl
  have hInt84 : (-100796371591510038917698042781973 : Int) * 1099511627776 ≤ (-1007547367707 : Int) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27176133723524479688785734402048 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.hi))) = N3.frac (-1007547367707) 1099511627776 := root129_rup_cert (-1007547367707 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P08.g.lo = N3.frac (-503773684849) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1007547369698 : Int) * 549755813888 = (-503773684849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.lo))) = q11EdgeS000G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P08.g.hi = N3.frac (-1007547367707) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1007547367707 : Int) * 1099511627776 = (-1007547367707 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P08AtanValue.hi))) = q11EdgeS000G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P08.l.lo = N3.frac (159658445919) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159658445919 : Int) * 1099511627776 = (159658445919 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.lo) = q11EdgeS000G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P08.l.hi = N3.frac (79829223821) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79829223821 : Int) * 549755813888 = (79829223821 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P08LogValue.hi) = q11EdgeS000G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P08.a.lo = N3.frac (1682849425091) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682849425091 : Int) * 1099511627776 = (1682849425091 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082P08AtanValue.lo = q11EdgeS000G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P08.a.hi = N3.frac (1682849425093) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682849425093 : Int) * 1099511627776 = (1682849425093 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082P08AtanValue.hi = q11EdgeS000G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P08_exact : edge (q11EdgeS000G026082X - pinnedEdge 8) q11EdgeS000G026082Y = q11EdgeS000G026082P08 := by
  rw [q11EdgeS000G026082P08U_exact]
  exact q11EdgeS000G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
