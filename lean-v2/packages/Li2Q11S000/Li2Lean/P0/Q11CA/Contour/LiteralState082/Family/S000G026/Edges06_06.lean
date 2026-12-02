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
def q11EdgeS000G026082P06U : Rat := ((281184940705713393369 : Rat) / 200082645882704405000)
def q11EdgeS000G026082P06LogArgument : Rat := ((79151651534373590893448719300388933170161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082P06AtanArgument : Rat := ((93728313568571131123 : Rat) / 3103414870000000000)
theorem q11EdgeS000G026082P06U_exact : q11EdgeS000G026082X - pinnedEdge 6 = q11EdgeS000G026082P06U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (32 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (281184940705713393369 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 6) = N3.frac (281184940705713393369) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P06U = N3.frac (281184940705713393369) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (281184940705713393369 : Int) * 200082645882704405000 = (281184940705713393369 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 6) = q11EdgeS000G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P06LogArgument_exact : q11EdgeS000G026082P06U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P06LogArgument := by
  have hBridge1 : q11EdgeS000G026082P06U = N3.frac (281184940705713393369) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281184940705713393369 : Int) * (281184940705713393369 : Int) * (40033065183423689990269516606404025000000 : Int) = (79064970879675556841348719300388933170161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082P06U * q11EdgeS000G026082P06U) = N3.frac (79064970879675556841348719300388933170161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06U ^ 2) = (q11EdgeS000G026082P06U * q11EdgeS000G026082P06U) := pow_two q11EdgeS000G026082P06U
  have hBridge8 : (q11EdgeS000G026082P06U ^ 2) = N3.frac (79064970879675556841348719300388933170161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((79064970879675556841348719300388933170161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P06U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P06LogArgument = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 = (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P06U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P06AtanArgument_exact : q11EdgeS000G026082P06U / q11EdgeS000G026082Y = q11EdgeS000G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P06U = N3.frac (281184940705713393369) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (281184940705713393369 : Int) * 40016529176540881 * (3103414870000000000 : Int) = (93728313568571131123 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P06U / q11EdgeS000G026082Y) = N3.frac (93728313568571131123) (3103414870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P06AtanArgument = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hInt10 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93728313568571131123 : Int) * 3103414870000000000 = (93728313568571131123 : Int) * 3103414870000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P06U / q11EdgeS000G026082Y) = q11EdgeS000G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P06LogK : Int := 1
def q11EdgeS000G026082P06LogDown : Rat := ((1086953507319 : Rat) / 1099511627776)
def q11EdgeS000G026082P06LogUp : Rat := ((135869188415 : Rat) / 137438953472)
def q11EdgeS000G026082P06LogY : Rat := ((-12558120457 : Rat) / 2186465135095)
theorem q11EdgeS000G026082P06LogK_exact : logRed q11EdgeS000G026082P06LogArgument = q11EdgeS000G026082P06LogK := by
  have hBridge1 : q11EdgeS000G026082P06LogArgument = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1063228249655685137525693579911679919441 : Int) * 79151651534373590893448719300388933170161 + (-2102169082798460415879507006255256822289 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P06LogArgument.num = (79151651534373590893448719300388933170161 : Int) ∧ q11EdgeS000G026082P06LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (1063228249655685137525693579911679919441) (-2102169082798460415879507006255256822289) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79151651534373590893448719300388933170161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79151651534373590893448719300388933170161 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79151651534373590893448719300388933170161 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (79151651534373590893448719300388933170161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P06LogArgument / pow2z (1 : Int)) = N3.frac (79151651534373590893448719300388933170161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (79151651534373590893448719300388933170161 : Int) * 3 ≤ (4 : Int) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82809566864268747241809974950065400489517 rfl
  have hBridge42 : (q11EdgeS000G026082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80066130366847379980539033212808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80066130366847379980539033212808049999999 rfl
  have hInt45 : (2 : Int) * 80066130366847379980539033212808050000000 ≤ (79151651534373590893448719300388933170161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77322693869426012719268091475550699510483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79151651534373590893448719300388933170161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G026082P06LogDown_exact : rdn (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK) = q11EdgeS000G026082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogArgument = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80066130366847379980539033212808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79151651534373590893448719300388933170161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK) = N3.frac (79151651534373590893448719300388933170161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80066130366847379980539033212808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086953507319 : Int) * 80066130366847379980539033212808050000000 ≤ (79151651534373590893448719300388933170161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12783149129283417510004959602683151991936 rfl
  have hInt18 : (79151651534373590893448719300388933170161 : Int) * 1099511627776 < ((1086953507319 : Int)+1) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67282981237563962470534073610124898008063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK)) = N3.frac (1086953507319) 1099511627776 := root129_rdn_cert (1086953507319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P06LogDown = N3.frac (1086953507319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086953507319 : Int) * 1099511627776 = (1086953507319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK)) = q11EdgeS000G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P06LogUp_exact : rup (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK) = q11EdgeS000G026082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogArgument = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80066130366847379980539033212808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79151651534373590893448719300388933170161 : Int) * 1 * (80066130366847379980539033212808050000000 : Int) = (79151651534373590893448719300388933170161 : Int) * 40033065183423689990269516606404025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK) = N3.frac (79151651534373590893448719300388933170161) (80066130366847379980539033212808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80066130366847379980539033212808050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086953507320 : Int)-1) * 80066130366847379980539033212808050000000 < (79151651534373590893448719300388933170161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12783149129283417510004959602683151991935 rfl
  have hInt18 : (79151651534373590893448719300388933170161 : Int) * 1099511627776 ≤ (1086953507320 : Int) * 80066130366847379980539033212808050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67282981237563962470534073610124898008064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK)) = N3.frac (1086953507320) 1099511627776 := root129_rup_cert (1086953507320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P06LogUp = N3.frac (135869188415) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086953507320 : Int) * 137438953472 = (135869188415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P06LogArgument / pow2z q11EdgeS000G026082P06LogK)) = q11EdgeS000G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P06LogY_exact : logCoordinate q11EdgeS000G026082P06LogDown = q11EdgeS000G026082P06LogY := by
  have hBridge1 : q11EdgeS000G026082P06LogDown = N3.frac (1086953507319) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086953507319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12558120457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P06LogDown - (1 : Rat)) = N3.frac (-12558120457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086953507319 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186465135095 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P06LogDown + (1 : Rat)) = N3.frac (2186465135095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12558120457 : Int) * 1099511627776 * (2186465135095 : Int) = (-12558120457 : Int) * 1099511627776 * (2186465135095 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P06LogDown - (1 : Rat)) / (q11EdgeS000G026082P06LogDown + (1 : Rat))) = N3.frac (-12558120457) (2186465135095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P06LogDown = ((q11EdgeS000G026082P06LogDown - (1 : Rat)) / (q11EdgeS000G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P06LogDown = N3.frac (-12558120457) (2186465135095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt23 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12558120457 : Int) * 2186465135095 = (-12558120457 : Int) * 2186465135095 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P06LogDown = q11EdgeS000G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P06LogH0 : Rat := ((1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612 : Rat) / 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125)
def q11EdgeS000G026082P06LogH1 : Rat := ((120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063 : Rat) / 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125)
def q11EdgeS000G026082P06LogH2 : Rat := ((15143588615304089275330558200401798960500878307225908904785468234898054572512 : Rat) / 75716158908062088176922216567445076329540640765683546307183995421783273953125)
def q11EdgeS000G026082P06LogH3 : Rat := ((2262645749489889390208258863291193871579452146275663 : Rat) / 15838113864030918236457048235062277803611569567783125)
def q11EdgeS000G026082P06LogH4 : Rat := ((52588347014350675304248916 : Rat) / 473282348911613663465243475)
def q11EdgeS000G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P06LogP1 : Rat := ((157706389412521888849 : Rat) / 4780629786985996600659025)
def q11EdgeS000G026082P06LogP2 : Rat := ((24871305261533996117844621301546710544801 : Rat) / 22854421160217775232982753585948452819064313950625)
def q11EdgeS000G026082P06LogP3 : Rat := ((3922363752773184953113369710299708208857938272732974356824049 : Rat) / 109258526562860156099454857961681206824733969358850716171982677376310640625)
def q11EdgeS000G026082P06LogP4 : Rat := ((618581825412408639031490163369295865500742819189241836419973371231998606228129601 : Rat) / 522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625)
def q11EdgeS000G026082P06LogP5 : Rat := ((97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249 : Rat) / 2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625)
def q11EdgeS000G026082P06LogP6 : Rat := ((15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401 : Rat) / 11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625)
theorem q11EdgeS000G026082P06LogH6_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 6 0 = q11EdgeS000G026082P06LogH6 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P06LogH5_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 5 1 = q11EdgeS000G026082P06LogH5 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4780629786985996600659025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH6)) = q11EdgeS000G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 5 0 q11EdgeS000G026082P06LogH6 q11EdgeS000G026082P06LogH5 q11EdgeS000G026082P06LogH6_exact hBridge32
theorem q11EdgeS000G026082P06LogH4_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 4 2 = q11EdgeS000G026082P06LogH4 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH4 = N3.frac (52588347014350675304248916) (473282348911613663465243475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52586927656845962607249275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (1 : Int) * (52586927656845962607249275 : Int) = (157706389412521888849 : Int) * 4780629786985996600659025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH5) = N3.frac (157706389412521888849) (52586927656845962607249275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52586927656845962607249275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473282348911613663465243475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52586927656845962607249275 + (157706389412521888849 : Int) * 9) * (473282348911613663465243475 : Int) = (52588347014350675304248916 : Int) * 9 * 52586927656845962607249275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH5)) = N3.frac (52588347014350675304248916) (473282348911613663465243475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473282348911613663465243475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473282348911613663465243475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52588347014350675304248916 : Int) * 473282348911613663465243475 = (52588347014350675304248916 : Int) * 473282348911613663465243475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH5)) = q11EdgeS000G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 4 1 q11EdgeS000G026082P06LogH5 q11EdgeS000G026082P06LogH4 q11EdgeS000G026082P06LogH5_exact hBridge32
theorem q11EdgeS000G026082P06LogH3_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 3 3 = q11EdgeS000G026082P06LogH3 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH3 = N3.frac (2262645749489889390208258863291193871579452146275663) (15838113864030918236457048235062277803611569567783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH4 = N3.frac (52588347014350675304248916) (473282348911613663465243475) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473282348911613663465243475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2262587694861559748065292605008896829087367081111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (52588347014350675304248916 : Int) * (2262587694861559748065292605008896829087367081111875 : Int) = (8293518332806020423751183185291784583580737684 : Int) * 4780629786985996600659025 * 473282348911613663465243475 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH4) = N3.frac (8293518332806020423751183185291784583580737684) (2262587694861559748065292605008896829087367081111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2262587694861559748065292605008896829087367081111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15838113864030918236457048235062277803611569567783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2262587694861559748065292605008896829087367081111875 + (8293518332806020423751183185291784583580737684 : Int) * 7) * (15838113864030918236457048235062277803611569567783125 : Int) = (2262645749489889390208258863291193871579452146275663 : Int) * 7 * 2262587694861559748065292605008896829087367081111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH4)) = N3.frac (2262645749489889390208258863291193871579452146275663) (15838113864030918236457048235062277803611569567783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15838113864030918236457048235062277803611569567783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15838113864030918236457048235062277803611569567783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2262645749489889390208258863291193871579452146275663 : Int) * 15838113864030918236457048235062277803611569567783125 = (2262645749489889390208258863291193871579452146275663 : Int) * 15838113864030918236457048235062277803611569567783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH4)) = q11EdgeS000G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 3 2 q11EdgeS000G026082P06LogH4 q11EdgeS000G026082P06LogH3 q11EdgeS000G026082P06LogH4_exact hBridge32
theorem q11EdgeS000G026082P06LogH2_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 2 4 = q11EdgeS000G026082P06LogH2 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH2 = N3.frac (15143588615304089275330558200401798960500878307225908904785468234898054572512) (75716158908062088176922216567445076329540640765683546307183995421783273953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH3 = N3.frac (2262645749489889390208258863291193871579452146275663) (15838113864030918236457048235062277803611569567783125) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15838113864030918236457048235062277803611569567783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (2262645749489889390208258863291193871579452146275663 : Int) * (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) = (356833691671639946114886912783694592750154089199643348669150541399781887 : Int) * 4780629786985996600659025 * 15838113864030918236457048235062277803611569567783125 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH3) = N3.frac (356833691671639946114886912783694592750154089199643348669150541399781887) (75716158908062088176922216567445076329540640765683546307183995421783273953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75716158908062088176922216567445076329540640765683546307183995421783273953125 + (356833691671639946114886912783694592750154089199643348669150541399781887 : Int) * 5) * (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) = (15143588615304089275330558200401798960500878307225908904785468234898054572512 : Int) * 5 * 75716158908062088176922216567445076329540640765683546307183995421783273953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH3)) = N3.frac (15143588615304089275330558200401798960500878307225908904785468234898054572512) (75716158908062088176922216567445076329540640765683546307183995421783273953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15143588615304089275330558200401798960500878307225908904785468234898054572512 : Int) * 75716158908062088176922216567445076329540640765683546307183995421783273953125 = (15143588615304089275330558200401798960500878307225908904785468234898054572512 : Int) * 75716158908062088176922216567445076329540640765683546307183995421783273953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH3)) = q11EdgeS000G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 2 3 q11EdgeS000G026082P06LogH3 q11EdgeS000G026082P06LogH2 q11EdgeS000G026082P06LogH3_exact hBridge32
theorem q11EdgeS000G026082P06LogH1_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 1 5 = q11EdgeS000G026082P06LogH1 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH1 = N3.frac (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063) (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH2 = N3.frac (15143588615304089275330558200401798960500878307225908904785468234898054572512) (75716158908062088176922216567445076329540640765683546307183995421783273953125) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75716158908062088176922216567445076329540640765683546307183995421783273953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (15143588615304089275330558200401798960500878307225908904785468234898054572512 : Int) * (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) = (2388240683268179836083464451512791550843823527084417763036982681752886221142841670376131474718688 : Int) * 4780629786985996600659025 * 75716158908062088176922216567445076329540640765683546307183995421783273953125 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH2) = N3.frac (2388240683268179836083464451512791550843823527084417763036982681752886221142841670376131474718688) (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 + (2388240683268179836083464451512791550843823527084417763036982681752886221142841670376131474718688 : Int) * 3) * (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) = (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063 : Int) * 3 * 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH2)) = N3.frac (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063) (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063 : Int) * 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 = (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063 : Int) * 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH2)) = q11EdgeS000G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 1 4 q11EdgeS000G026082P06LogH2 q11EdgeS000G026082P06LogH1 q11EdgeS000G026082P06LogH2_exact hBridge32
theorem q11EdgeS000G026082P06LogH0_exact : hsum (q11EdgeS000G026082P06LogY ^ 2) 0 6 = q11EdgeS000G026082P06LogH0 := by
  have hBridge1 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt2 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge6 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge8 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P06LogH0 = N3.frac (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612) (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P06LogH1 = N3.frac (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063) (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125) := rfl
  have hInt19 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (157706389412521888849 : Int) * (120659363118032178037922936625518756618486250044520634721461373119780195173652192647917219962127453063 : Int) * (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) = (19028752506159263964933931611651832927531236795408306477410256535755817691516797281172249200035079784902544689026350594487 : Int) * 4780629786985996600659025 * 361970924632046729574260559483201731480806218662980650911095008411295326862293149418740531491958203125 := rfl
  have hBridge23 : ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH1) = N3.frac (19028752506159263964933931611651832927531236795408306477410256535755817691516797281172249200035079784902544689026350594487) (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 + (19028752506159263964933931611651832927531236795408306477410256535755817691516797281172249200035079784902544689026350594487 : Int) * 1) * (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) = (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612 : Int) * 1 * 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH1)) = N3.frac (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612) (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612 : Int) * 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 = (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612 : Int) * 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P06LogY ^ 2) * q11EdgeS000G026082P06LogH1)) = q11EdgeS000G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 0 5 q11EdgeS000G026082P06LogH1 q11EdgeS000G026082P06LogH0 q11EdgeS000G026082P06LogH1_exact hBridge32
theorem q11EdgeS000G026082P06LogP0_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P06LogP0 := by
  have hBridge1 : q11EdgeS000G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P06LogP1_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P06LogP1 := by
  have hBridge1 : q11EdgeS000G026082P06LogP1 = N3.frac (157706389412521888849) (4780629786985996600659025) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (157706389412521888849 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 1 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP0 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157706389412521888849 : Int) * 4780629786985996600659025 = (157706389412521888849 : Int) * 4780629786985996600659025 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP0 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 0 q11EdgeS000G026082P06LogP0 q11EdgeS000G026082P06LogP1 q11EdgeS000G026082P06LogP0_exact hBridge19
theorem q11EdgeS000G026082P06LogP2_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P06LogP2 := by
  have hBridge1 : q11EdgeS000G026082P06LogP2 = N3.frac (24871305261533996117844621301546710544801) (22854421160217775232982753585948452819064313950625) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP1 = N3.frac (157706389412521888849) (4780629786985996600659025) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22854421160217775232982753585948452819064313950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157706389412521888849 : Int) * (157706389412521888849 : Int) * (22854421160217775232982753585948452819064313950625 : Int) = (24871305261533996117844621301546710544801 : Int) * 4780629786985996600659025 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP1 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (24871305261533996117844621301546710544801) (22854421160217775232982753585948452819064313950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22854421160217775232982753585948452819064313950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22854421160217775232982753585948452819064313950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24871305261533996117844621301546710544801 : Int) * 22854421160217775232982753585948452819064313950625 = (24871305261533996117844621301546710544801 : Int) * 22854421160217775232982753585948452819064313950625 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP1 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 1 q11EdgeS000G026082P06LogP1 q11EdgeS000G026082P06LogP2 q11EdgeS000G026082P06LogP1_exact hBridge19
theorem q11EdgeS000G026082P06LogP3_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P06LogP3 := by
  have hBridge1 : q11EdgeS000G026082P06LogP3 = N3.frac (3922363752773184953113369710299708208857938272732974356824049) (109258526562860156099454857961681206824733969358850716171982677376310640625) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP2 = N3.frac (24871305261533996117844621301546710544801) (22854421160217775232982753585948452819064313950625) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (22854421160217775232982753585948452819064313950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109258526562860156099454857961681206824733969358850716171982677376310640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24871305261533996117844621301546710544801 : Int) * (157706389412521888849 : Int) * (109258526562860156099454857961681206824733969358850716171982677376310640625 : Int) = (3922363752773184953113369710299708208857938272732974356824049 : Int) * 22854421160217775232982753585948452819064313950625 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP2 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (3922363752773184953113369710299708208857938272732974356824049) (109258526562860156099454857961681206824733969358850716171982677376310640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109258526562860156099454857961681206824733969358850716171982677376310640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109258526562860156099454857961681206824733969358850716171982677376310640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922363752773184953113369710299708208857938272732974356824049 : Int) * 109258526562860156099454857961681206824733969358850716171982677376310640625 = (3922363752773184953113369710299708208857938272732974356824049 : Int) * 109258526562860156099454857961681206824733969358850716171982677376310640625 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP2 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 2 q11EdgeS000G026082P06LogP2 q11EdgeS000G026082P06LogP3 q11EdgeS000G026082P06LogP2_exact hBridge19
theorem q11EdgeS000G026082P06LogP4_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P06LogP4 := by
  have hBridge1 : q11EdgeS000G026082P06LogP4 = N3.frac (618581825412408639031490163369295865500742819189241836419973371231998606228129601) (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP3 = N3.frac (3922363752773184953113369710299708208857938272732974356824049) (109258526562860156099454857961681206824733969358850716171982677376310640625) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (109258526562860156099454857961681206824733969358850716171982677376310640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3922363752773184953113369710299708208857938272732974356824049 : Int) * (157706389412521888849 : Int) * (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 : Int) = (618581825412408639031490163369295865500742819189241836419973371231998606228129601 : Int) * 109258526562860156099454857961681206824733969358850716171982677376310640625 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP3 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (618581825412408639031490163369295865500742819189241836419973371231998606228129601) (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (618581825412408639031490163369295865500742819189241836419973371231998606228129601 : Int) * 522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 = (618581825412408639031490163369295865500742819189241836419973371231998606228129601 : Int) * 522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP3 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 3 q11EdgeS000G026082P06LogP3 q11EdgeS000G026082P06LogP4 q11EdgeS000G026082P06LogP3_exact hBridge19
theorem q11EdgeS000G026082P06LogP5_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P06LogP5 := by
  have hBridge1 : q11EdgeS000G026082P06LogP5 = N3.frac (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249) (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP4 = N3.frac (618581825412408639031490163369295865500742819189241836419973371231998606228129601) (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618581825412408639031490163369295865500742819189241836419973371231998606228129601 : Int) * (157706389412521888849 : Int) * (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 : Int) = (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249 : Int) * 522324566568609999385657372991633090159893533424214503479213576351075507737796752407994994937890625 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP4 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249) (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249 : Int) * 2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 = (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249 : Int) * 2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP4 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 4 q11EdgeS000G026082P06LogP4 q11EdgeS000G026082P06LogP5 q11EdgeS000G026082P06LogP4_exact hBridge19
theorem q11EdgeS000G026082P06LogP6_exact : (q11EdgeS000G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P06LogP6 := by
  have hBridge1 : q11EdgeS000G026082P06LogP6 = N3.frac (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401) (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625) := rfl
  have hBridge2 : q11EdgeS000G026082P06LogP5 = N3.frac (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249) (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625) := rfl
  have hBridge3 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hInt4 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge8 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge10 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge9.trans hBridge8
  have hInt11 : (2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97554306241997945280849931129907472605017347199507920654042012993375876572177572828284187400888719249 : Int) * (157706389412521888849 : Int) * (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 : Int) = (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401 : Int) * 2497040381412447022757863412117451542981425434057545906546814748925622485537774216703236923191225524466612518960818369140625 * 4780629786985996600659025 := rfl
  have hBridge15 : (q11EdgeS000G026082P06LogP5 * (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401) (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401 : Int) * 11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 = (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401 : Int) * 11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 := rfl
  have hBridge19 : (q11EdgeS000G026082P06LogP5 * (q11EdgeS000G026082P06LogY ^ 2)) = q11EdgeS000G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06LogY ^ 2) 5 q11EdgeS000G026082P06LogP5 q11EdgeS000G026082P06LogP6 q11EdgeS000G026082P06LogP5_exact hBridge19
def q11EdgeS000G026082P06LogPositive : QI := ⟨((749492996969 : Rat) / 1099511627776), ((749492996971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P06LogPositive_exact : logPos q11EdgeS000G026082P06LogArgument q11EdgeS000G026082P06LogK = q11EdgeS000G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P06LogArgument q11EdgeS000G026082P06LogK q11EdgeS000G026082P06LogDown q11EdgeS000G026082P06LogUp q11EdgeS000G026082P06LogY q11EdgeS000G026082P06LogH0 q11EdgeS000G026082P06LogP6 q11EdgeS000G026082P06LogPositive
    q11EdgeS000G026082P06LogDown_exact q11EdgeS000G026082P06LogUp_exact q11EdgeS000G026082P06LogY_exact q11EdgeS000G026082P06LogH0_exact q11EdgeS000G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06LogDown = N3.frac (1086953507319) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P06LogUp = N3.frac (135869188415) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G026082P06LogY = N3.frac (-12558120457) (2186465135095) := rfl
  have hBridge7 : q11EdgeS000G026082P06LogH0 = N3.frac (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612) (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125) := rfl
  have hBridge8 : q11EdgeS000G026082P06LogP6 = N3.frac (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401) (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086953507319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086953507318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186465135095 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186465135094 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12558120457 : Int) * 1 < (0 : Int) * 2186465135095 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12558120456 rfl
  have hBridge16 : q11EdgeS000G026082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P06LogY) = N3.frac (12558120457) (2186465135095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12558120457) (2186465135095))
  have hInt18 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12558120457 : Int) * (1730468013071331946035164278529005571119055357038674721543420031261992138295369048972624360020719323535147378184536156165047612 : Int) * (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) = (-21731425755135237111741816567550750730537177461742819960783201708334802998500247162267748808552728280741935848489139023792431084636198684 : Int) * 2186465135095 * 1730448984318825786771199344597393919286127825801879313236942621005456382477677532175343187771519288455362475639847129814453125 := rfl
  have hBridge22 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0) = N3.frac (-21731425755135237111741816567550750730537177461742819960783201708334802998500247162267748808552728280741935848489139023792431084636198684) (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21731425755135237111741816567550750730537177461742819960783201708334802998500247162267748808552728280741935848489139023792431084636198684 : Int) * (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) = (-43462851510270474223483633135101501461074354923485639921566403416669605997000494324535497617105456561483871696978278047584862169272397368 : Int) * 1 * 3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) = N3.frac (-43462851510270474223483633135101501461074354923485639921566403416669605997000494324535497617105456561483871696978278047584862169272397368) (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26100764935541183832437072995159074724213861483196522508050158887584655844467115442302617112901149124983581743443231788387059570146415725236687880576243896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12558120457 : Int) * (15384937409068942771965216768229556786474704502815135324399731995018221080537440006118996084953507421968284306853944754401 : Int) * (26100764935541183832437072995159074724213861483196522508050158887584655844467115442302617112901149124983581743443231788387059570146415725236687880576243896484375 : Int) = (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 2186465135095 * 11937425626687218315924249693167996023573868632008625643147673357016793627285769662048816065391553384532419800927972220924026858154604497597900390625 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) = N3.frac (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257) (26100764935541183832437072995159074724213861483196522508050158887584655844467115442302617112901149124983581743443231788387059570146415725236687880576243896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186465135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12558120457 : Int) * (-12558120457 : Int) * (4780629786985996600659025 : Int) = (157706389412521888849 : Int) * 2186465135095 * 2186465135095 := rfl
  have hBridge37 : (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) = N3.frac (157706389412521888849) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P06LogY ^ 2) = (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogY) := pow_two q11EdgeS000G026082P06LogY
  have hBridge39 : (q11EdgeS000G026082P06LogY ^ 2) = N3.frac (157706389412521888849) (4780629786985996600659025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4780629786985996600659025 - (157706389412521888849 : Int) * 1) * (4780629786985996600659025 : Int) = (4780472080596584078770176 : Int) * 1 * 4780629786985996600659025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2)) = N3.frac (4780472080596584078770176) (4780629786985996600659025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26100764935541183832437072995159074724213861483196522508050158887584655844467115442302617112901149124983581743443231788387059570146415725236687880576243896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4780629786985996600659025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26099903907270370104179362981743117770641237031758546141370074479435403364752539657188831467586628447092673882302533683829063343854106738813758655692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4780472080596584078770176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 4780629786985996600659025 * (26099903907270370104179362981743117770641237031758546141370074479435403364752539657188831467586628447092673882302533683829063343854106738813758655692800000000000 : Int) = (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 26100764935541183832437072995159074724213861483196522508050158887584655844467115442302617112901149124983581743443231788387059570146415725236687880576243896484375 * (4780472080596584078770176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))) = N3.frac (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257) (26099903907270370104179362981743117770641237031758546141370074479435403364752539657188831467586628447092673882302533683829063343854106738813758655692800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26099903907270370104179362981743117770641237031758546141370074479435403364752539657188831467586628447092673882302533683829063343854106738813758655692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * (13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 : Int) = (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 1 * 26099903907270370104179362981743117770641237031758546141370074479435403364752539657188831467586628447092673882302533683829063343854106738813758655692800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2)))) = N3.frac (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257) (13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G026082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G026082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G026082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135869188415 : Int) * 1099511627776 - (1086953507319 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086953507319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086953507319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086953507319 : Int) = (1 : Int) * 1099511627776 * (1086953507319 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) / q11EdgeS000G026082P06LogDown) = N3.frac (1) (1086953507319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43462851510270474223483633135101501461074354923485639921566403416669605997000494324535497617105456561483871696978278047584862169272397368 : Int) * 13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 - (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875) * (602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000 : Int) = (-6925764939598769350090095077570426373549511288542090403168168570748388585331728406864128261538097412149557831226049669672526503443552294656125253987580816957299 : Int) * 3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 * 13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) = N3.frac (-6925764939598769350090095077570426373549511288542090403168168570748388585331728406864128261538097412149557831226049669672526503443552294656125253987580816957299) (602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6925764939598769350090095077570426373549511288542090403168168570748388585331728406864128261538097412149557831226049669672526503443552294656125253987580816957299 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000) * (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Int) = (20067288236516174042043848687447326630989663295416761352510491088579814749903790599305306415516090144294287852902511917633697192084790544860097460989753900685268826656697 : Int) * 602907780257945549406543284878266020501812575433622415865648720474957817725783666081062006901251117127840766681188528096451363243029865666597824946503680000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogK : Rat) * L2.lo)) = N3.frac (20067288236516174042043848687447326630989663295416761352510491088579814749903790599305306415516090144294287852902511917633697192084790544860097460989753900685268826656697) (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43462851510270474223483633135101501461074354923485639921566403416669605997000494324535497617105456561483871696978278047584862169272397368 : Int) * 13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 + (193205897206493267547978674789543024752271167529832765006567605611955744239245869895253169910757551449721242359094588931391038881257 : Int) * 3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875) * (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) = (-34628824697993846750450475298591007358347666835544304263071965418192663527875904601286407514966933222216197264523283849592643747446547503378926183635244121645761 : Int) * 3783566372273666960424460038840316354116875002601344679321497569581458574046185196209607952278842873025952389177072001254906254236669921875 * 13049951953635185052089681490871558885320618515879273070685037239717701682376269828594415733793314223546336941151266841914531671927053369406879327846400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) = N3.frac (-34628824697993846750450475298591007358347666835544304263071965418192663527875904601286407514966933222216197264523283849592643747446547503378926183635244121645761) (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086953507319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34628824697993846750450475298591007358347666835544304263071965418192663527875904601286407514966933222216197264523283849592643747446547503378926183635244121645761 : Int) * 1086953507319 + (1 : Int) * 3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000) * (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) = (-34628824695220463269932372129393135205553546556977745014364946269681185847902213041434518907175213232282260827212282920181471293314990243177563622201644121645761 : Int) * 3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 * 1086953507319 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) / q11EdgeS000G026082P06LogDown)) = N3.frac (-34628824695220463269932372129393135205553546556977745014364946269681185847902213041434518907175213232282260827212282920181471293314990243177563622201644121645761) (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34628824695220463269932372129393135205553546556977745014364946269681185847902213041434518907175213232282260827212282920181471293314990243177563622201644121645761 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000) * (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Int) = (20067288236543257865125222146038622767798518044539066402354094208318377925275711230118401254277263895845760883795326575971786694597570953752532221379904382047316904046663 : Int) * 3014538901289727747032716424391330102509062877168112079328243602374789088628918330405310034506255585639203833405942640482256816215149328332989124732518400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) / q11EdgeS000G026082P06LogDown)) + ((q11EdgeS000G026082P06LogK : Rat) * L2.hi)) = N3.frac (20067288236543257865125222146038622767798518044539066402354094208318377925275711230118401254277263895845760883795326575971786694597570953752532221379904382047316904046663) (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749492996969 : Int) * 29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 ≤ (20067288236516174042043848687447326630989663295416761352510491088579814749903790599305306415516090144294287852902511917633697192084790544860097460989753900685268826656697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4784882272211545875632312790175315887220139159269726792809323613171467638968814592553044361390512969508319429908170455762720067708030950003501605801369461454498401615872 rfl
  have hInt115 : (20067288236516174042043848687447326630989663295416761352510491088579814749903790599305306415516090144294287852902511917633697192084790544860097460989753900685268826656697 : Int) * 1099511627776 < ((749492996969 : Int)+1) * 29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24653974185695951653984058541771267145094928000575117731880555316269832054672965977811311444334639233999530505696738142696819153143036709498345315414630538545501598384127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogK : Rat) * L2.lo))) = N3.frac (749492996969) 1099511627776 := root129_rdn_cert (749492996969 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749492996971 : Int)-1) * 29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 < (20067288236543257865125222146038622767798518044539066402354094208318377925275711230118401254277263895845760883795326575971786694597570953752532221379904382047316904046663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5125004216902179907494888746593008232718804662189762672778877196321974934109682604751099432390078413523449065889341707108410471820771978960539284560800621667236590911487 rfl
  have hInt119 : (20067288236543257865125222146038622767798518044539066402354094208318377925275711230118401254277263895845760883795326575971786694597570953752532221379904382047316904046663 : Int) * 1099511627776 ≤ (749492996971 : Int) * 29438856457907497529616371331946583032315067159844844524689878929441299693641780570364355805725152203507849935604908598459539220851067659501846921216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24313852241005317622121482585353574799596262497655081851911001733119324759532097965613256373335073789984400869715566891351128749030295680541307636655199378332763409088512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) / q11EdgeS000G026082P06LogDown)) + ((q11EdgeS000G026082P06LogK : Rat) * L2.hi))) = N3.frac (749492996971) 1099511627776 := root129_rup_cert (749492996971 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P06LogPositive.lo = N3.frac (749492996969) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G026082P06LogPositive.hi = N3.frac (749492996971) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749492996969 : Int) * 1099511627776 = (749492996969 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogK : Rat) * L2.lo))) = q11EdgeS000G026082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749492996971 : Int) * 1099511627776 = (749492996971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P06LogY * q11EdgeS000G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P06LogY) * q11EdgeS000G026082P06LogP6) / ((1 : Rat) - (q11EdgeS000G026082P06LogY ^ 2))))) + ((q11EdgeS000G026082P06LogUp - q11EdgeS000G026082P06LogDown) / q11EdgeS000G026082P06LogDown)) + ((q11EdgeS000G026082P06LogK : Rat) * L2.hi))) = q11EdgeS000G026082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P06LogValue : QI := ⟨((749492996969 : Rat) / 1099511627776), ((749492996971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P06LogValue_exact : logI q11EdgeS000G026082P06LogArgument = q11EdgeS000G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P06LogArgument q11EdgeS000G026082P06LogK q11EdgeS000G026082P06LogPositive q11EdgeS000G026082P06LogValue q11EdgeS000G026082P06LogK_exact q11EdgeS000G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06LogArgument = N3.frac (79151651534373590893448719300388933170161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (79151651534373590893448719300388933170161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79151651534373590893448719300388933170160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P06LogPositive.lo = N3.frac (749492996969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P06LogPositive.hi = N3.frac (749492996971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P06LogValue.lo = N3.frac (749492996969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P06LogValue.hi = N3.frac (749492996971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749492996969 : Int) * 1099511627776 = (749492996969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P06LogPositive.lo = q11EdgeS000G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749492996971 : Int) * 1099511627776 = (749492996971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P06LogPositive.hi = q11EdgeS000G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P06AtanMagnitude : Rat := ((93728313568571131123 : Rat) / 3103414870000000000)
def q11EdgeS000G026082P06AtanReduced : Rat := ((3103414870000000000 : Rat) / 93728313568571131123)
def q11EdgeS000G026082P06AtanRatio : Rat := ((3103414870000000000 : Rat) / 93728313568571131123)
def q11EdgeS000G026082P06AtanDown : Rat := ((36405655937 : Rat) / 1099511627776)
def q11EdgeS000G026082P06AtanUp : Rat := ((18202827969 : Rat) / 549755813888)
def q11EdgeS000G026082P06AtanIndex : Nat := 0
theorem q11EdgeS000G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P06AtanArgument = q11EdgeS000G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P06AtanArgument = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (0 : Int) * 3103414870000000000 ≤ (93728313568571131123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93728313568571131123 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P06AtanMagnitude = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93728313568571131123 : Int) * 3103414870000000000 = (93728313568571131123 : Int) * 3103414870000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P06AtanArgument = q11EdgeS000G026082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P06AtanMagnitude = q11EdgeS000G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P06AtanMagnitude = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (1 : Int) * 3103414870000000000 < (93728313568571131123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90624898698571131122 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3103414870000000000 * (93728313568571131123 : Int) = (3103414870000000000 : Int) * 1 * (93728313568571131123 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P06AtanMagnitude) = N3.frac (3103414870000000000) (93728313568571131123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P06AtanReduced = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hInt14 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3103414870000000000 : Int) * 93728313568571131123 = (3103414870000000000 : Int) * 93728313568571131123 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P06AtanMagnitude) = q11EdgeS000G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P06AtanIndex_exact : atIdx q11EdgeS000G026082P06AtanReduced = q11EdgeS000G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P06AtanReduced = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93728313568571131123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93728313568571131122 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3103414870000000000 : Int) * 8 < (1 : Int) * 93728313568571131123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68900994608571131122 rfl
  have hBridge13 : q11EdgeS000G026082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P06AtanIndex]
theorem q11EdgeS000G026082P06AtanRatio_exact : (q11EdgeS000G026082P06AtanReduced - (q11EdgeS000G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P06AtanReduced * ((q11EdgeS000G026082P06AtanIndex : Rat) / 4)) = q11EdgeS000G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P06AtanReduced = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3103414870000000000 : Int) * 1 - (0 : Int) * 93728313568571131123) * (93728313568571131123 : Int) = (3103414870000000000 : Int) * 93728313568571131123 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P06AtanReduced - ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3103414870000000000) (93728313568571131123) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103414870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93728313568571131123 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P06AtanReduced * ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P06AtanReduced * ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3103414870000000000 : Int) * 1 * (93728313568571131123 : Int) = (3103414870000000000 : Int) * 93728313568571131123 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P06AtanReduced - ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P06AtanReduced * ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3103414870000000000) (93728313568571131123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P06AtanRatio = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hInt35 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93728313568571131123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3103414870000000000 : Int) * 93728313568571131123 = (3103414870000000000 : Int) * 93728313568571131123 := rfl
  have hBridge38 : ((q11EdgeS000G026082P06AtanReduced - ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P06AtanReduced * ((q11EdgeS000G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P06AtanDown_exact : rdn q11EdgeS000G026082P06AtanRatio = q11EdgeS000G026082P06AtanDown := by
  have hBridge1 : q11EdgeS000G026082P06AtanRatio = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hInt2 : 0 < (93728313568571131123 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36405655937 : Int) * 93728313568571131123 ≤ (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45294172745149572749 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 < ((36405655937 : Int)+1) * 93728313568571131123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48434140823421558373 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P06AtanRatio) = N3.frac (36405655937) 1099511627776 := root129_rdn_cert (36405655937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36405655937 : Int) * 1099511627776 = (36405655937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P06AtanRatio) = q11EdgeS000G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P06AtanUp_exact : rup q11EdgeS000G026082P06AtanRatio = q11EdgeS000G026082P06AtanUp := by
  have hBridge1 : q11EdgeS000G026082P06AtanRatio = N3.frac (3103414870000000000) (93728313568571131123) := rfl
  have hInt2 : 0 < (93728313568571131123 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36405655938 : Int)-1) * 93728313568571131123 < (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45294172745149572748 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 ≤ (36405655938 : Int) * 93728313568571131123 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48434140823421558374 rfl
  have hBridge5 : (rup q11EdgeS000G026082P06AtanRatio) = N3.frac (36405655938) 1099511627776 := root129_rup_cert (36405655938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P06AtanUp = N3.frac (18202827969) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36405655938 : Int) * 549755813888 = (18202827969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P06AtanRatio) = q11EdgeS000G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P06AtanH0 : Rat := ((1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G026082P06AtanH1 : Rat := ((352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G026082P06AtanH2 : Rat := ((174781000199620936373976365547833185856326147867745420434166860643223771859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G026082P06AtanH3 : Rat := ((144565397497083046848909925420427800574489712073279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G026082P06AtanH4 : Rat := ((13286255669703091911636215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P06AtanP1 : Rat := ((1325371784203223347969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P06AtanP2 : Rat := ((1756610366362035638537552342551729256424961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P06AtanP3 : Rat := ((2328161815415129003849239440442860622856885182761551478240254209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P06AtanP4 : Rat := ((3085679979210565067164056853959194261000299407180456381706953838012564368898623851521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P06AtanP5 : Rat := ((4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P06AtanP6 : Rat := ((5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P06AtanH6_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 6 0 = q11EdgeS000G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P06AtanH5_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 5 1 = q11EdgeS000G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1325371784203223347969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH6)) = q11EdgeS000G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 5 0 q11EdgeS000G026082P06AtanH6 q11EdgeS000G026082P06AtanH5 q11EdgeS000G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34c9af1bb7824465 : q11EdgeS000G026082P06AtanH4 = N3.frac (13286255669703091911636215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanH4_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 4 2 = q11EdgeS000G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH4 = N3.frac (13286255669703091911636215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34c9af1bb7824465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1325371784203223347969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1325371784203223347969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH5) = N3.frac (-1325371784203223347969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1325371784203223347969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286255669703091911636215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH5)) = N3.frac (13286255669703091911636215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286255669703091911636215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286255669703091911636215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH5)) = q11EdgeS000G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 4 1 q11EdgeS000G026082P06AtanH5 q11EdgeS000G026082P06AtanH4 q11EdgeS000G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f43f86c33068142 : q11EdgeS000G026082P06AtanH3 = N3.frac (144565397497083046848909925420427800574489712073279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanH3_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 3 3 = q11EdgeS000G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH3 = N3.frac (144565397497083046848909925420427800574489712073279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f43f86c33068142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH4 = N3.frac (13286255669703091911636215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34c9af1bb7824465
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1325371784203223347969 : Int) * (13286255669703091911636215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17609228382334579036410431212031195921087097335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH4) = N3.frac (-17609228382334579036410431212031195921087097335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17609228382334579036410431212031195921087097335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144565397497083046848909925420427800574489712073279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH4)) = N3.frac (144565397497083046848909925420427800574489712073279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144565397497083046848909925420427800574489712073279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144565397497083046848909925420427800574489712073279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH4)) = q11EdgeS000G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 3 2 q11EdgeS000G026082P06AtanH4 q11EdgeS000G026082P06AtanH3 q11EdgeS000G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1836e6f103f1cca4 : q11EdgeS000G026082P06AtanH2 = N3.frac (174781000199620936373976365547833185856326147867745420434166860643223771859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanH2_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 2 4 = q11EdgeS000G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH2 = N3.frac (174781000199620936373976365547833185856326147867745420434166860643223771859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1836e6f103f1cca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH3 = N3.frac (144565397497083046848909925420427800574489712073279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f43f86c33068142
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1325371784203223347969 : Int) * (144565397497083046848909925420427800574489712073279 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-27371842687822450954017405143149442118951584588171283974430656949117193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH3) = N3.frac (-27371842687822450954017405143149442118951584588171283974430656949117193) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-27371842687822450954017405143149442118951584588171283974430656949117193 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174781000199620936373976365547833185856326147867745420434166860643223771859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH3)) = N3.frac (174781000199620936373976365547833185856326147867745420434166860643223771859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174781000199620936373976365547833185856326147867745420434166860643223771859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174781000199620936373976365547833185856326147867745420434166860643223771859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH3)) = q11EdgeS000G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 2 3 q11EdgeS000G026082P06AtanH3 q11EdgeS000G026082P06AtanH2 q11EdgeS000G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e8af2609fcabff1 : q11EdgeS000G026082P06AtanH1 = N3.frac (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanH1_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 1 5 = q11EdgeS000G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH1 = N3.frac (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e8af2609fcabff1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH2 = N3.frac (174781000199620936373976365547833185856326147867745420434166860643223771859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1836e6f103f1cca4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1325371784203223347969 : Int) * (174781000199620936373976365547833185856326147867745420434166860643223771859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-231649806079395536587664970794594014924711801128567561926741961612787772997078022206434227004371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH2) = N3.frac (-231649806079395536587664970794594014924711801128567561926741961612787772997078022206434227004371) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-231649806079395536587664970794594014924711801128567561926741961612787772997078022206434227004371 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH2)) = N3.frac (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH2)) = q11EdgeS000G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 1 4 q11EdgeS000G026082P06AtanH2 q11EdgeS000G026082P06AtanH1 q11EdgeS000G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3443b296dff5632f : q11EdgeS000G026082P06AtanH0 = N3.frac (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanH0_exact : hsum (-q11EdgeS000G026082P06AtanDown ^ 2) 0 6 = q11EdgeS000G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge8 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (-1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P06AtanH0 = N3.frac (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3443b296dff5632f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P06AtanH1 = N3.frac (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e8af2609fcabff1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1325371784203223347969 : Int) * (352206211120870768058590916547181504894521534387719139479335123329053466980808612731582310117530669 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-466804174440725654894724657205784383727147244833249090007310469583137779816803167226269080053455387852223300433216361261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH1) = N3.frac (-466804174440725654894724657205784383727147244833249090007310469583137779816803167226269080053455387852223300433216361261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-466804174440725654894724657205784383727147244833249090007310469583137779816803167226269080053455387852223300433216361261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH1)) = N3.frac (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P06AtanDown ^ 2)) * q11EdgeS000G026082P06AtanH1)) = q11EdgeS000G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P06AtanDown ^ 2) 0 5 q11EdgeS000G026082P06AtanH1 q11EdgeS000G026082P06AtanH0 q11EdgeS000G026082P06AtanH1_exact hBridge33
theorem q11EdgeS000G026082P06AtanP0_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37a547bb88b27601 : q11EdgeS000G026082P06AtanP1 = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP1_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP1 = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37a547bb88b27601
  have hBridge2 : q11EdgeS000G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP0 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1325371784203223347969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1325371784203223347969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP0 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 0 q11EdgeS000G026082P06AtanP0 q11EdgeS000G026082P06AtanP1 q11EdgeS000G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c09846333ab1c34c : q11EdgeS000G026082P06AtanP2 = N3.frac (1756610366362035638537552342551729256424961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP2_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP2 = N3.frac (1756610366362035638537552342551729256424961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c09846333ab1c34c
  have hBridge2 : q11EdgeS000G026082P06AtanP1 = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37a547bb88b27601
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1325371784203223347969 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1756610366362035638537552342551729256424961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP1 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (1756610366362035638537552342551729256424961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756610366362035638537552342551729256424961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1756610366362035638537552342551729256424961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP1 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 1 q11EdgeS000G026082P06AtanP1 q11EdgeS000G026082P06AtanP2 q11EdgeS000G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2a4ad3ac70e3e01 : q11EdgeS000G026082P06AtanP3 = N3.frac (2328161815415129003849239440442860622856885182761551478240254209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP3_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP3 = N3.frac (2328161815415129003849239440442860622856885182761551478240254209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2a4ad3ac70e3e01
  have hBridge2 : q11EdgeS000G026082P06AtanP2 = N3.frac (1756610366362035638537552342551729256424961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c09846333ab1c34c
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1756610366362035638537552342551729256424961 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2328161815415129003849239440442860622856885182761551478240254209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP2 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (2328161815415129003849239440442860622856885182761551478240254209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2328161815415129003849239440442860622856885182761551478240254209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2328161815415129003849239440442860622856885182761551478240254209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP2 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 2 q11EdgeS000G026082P06AtanP2 q11EdgeS000G026082P06AtanP3 q11EdgeS000G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a0d64a6837ee6f6 : q11EdgeS000G026082P06AtanP4 = N3.frac (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP4_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP4 = N3.frac (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a0d64a6837ee6f6
  have hBridge2 : q11EdgeS000G026082P06AtanP3 = N3.frac (2328161815415129003849239440442860622856885182761551478240254209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2a4ad3ac70e3e01
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2328161815415129003849239440442860622856885182761551478240254209 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP3 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP3 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 3 q11EdgeS000G026082P06AtanP3 q11EdgeS000G026082P06AtanP4 q11EdgeS000G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6af64163c292c4e : q11EdgeS000G026082P06AtanP5 = N3.frac (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP5_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP5 = N3.frac (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6af64163c292c4e
  have hBridge2 : q11EdgeS000G026082P06AtanP4 = N3.frac (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a0d64a6837ee6f6
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3085679979210565067164056853959194261000299407180456381706953838012564368898623851521 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP4 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP4 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 4 q11EdgeS000G026082P06AtanP4 q11EdgeS000G026082P06AtanP5 q11EdgeS000G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc9302bb3e43e98d : q11EdgeS000G026082P06AtanP6 = N3.frac (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanP6_exact : (q11EdgeS000G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P06AtanP6 = N3.frac (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc9302bb3e43e98d
  have hBridge2 : q11EdgeS000G026082P06AtanP5 = N3.frac (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6af64163c292c4e
  have hBridge3 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36405655937 : Int) * (36405655937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1325371784203223347969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P06AtanDown ^ 2) = (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanDown) := pow_two q11EdgeS000G026082P06AtanDown
  have hBridge10 : (q11EdgeS000G026082P06AtanDown ^ 2) = N3.frac (1325371784203223347969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4089673179526471750851391203774721742946377200459035536995748677928218418031450637370034799726895172910849 : Int) * (1325371784203223347969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P06AtanP5 * (q11EdgeS000G026082P06AtanDown ^ 2)) = N3.frac (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P06AtanP5 * (q11EdgeS000G026082P06AtanDown ^ 2)) = q11EdgeS000G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P06AtanDown ^ 2) 5 q11EdgeS000G026082P06AtanP5 q11EdgeS000G026082P06AtanP6 q11EdgeS000G026082P06AtanP5_exact hBridge19
def q11EdgeS000G026082P06AtanSeries : QI := ⟨((731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Rat) / (6435 * 2 ^ 520)), ((731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G026082P06AtanShifted : QI := ⟨((731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Rat) / (6435 * 2 ^ 520)), ((731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G026082P06AtanPositive : QI := ⟨((647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Rat) / (122737884521484375 * 2 ^ 520)), ((647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G026082P06AtanValue : QI := ⟨((1690716465601 : Rat) / 1099511627776), ((1690716465603 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_673c50019e74eafd : q11EdgeS000G026082P06AtanSeries.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b464d8b49e8c9921 : q11EdgeS000G026082P06AtanSeries.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanSeries_exact : atser q11EdgeS000G026082P06AtanRatio = q11EdgeS000G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P06AtanRatio q11EdgeS000G026082P06AtanDown q11EdgeS000G026082P06AtanUp q11EdgeS000G026082P06AtanH0 q11EdgeS000G026082P06AtanP6 q11EdgeS000G026082P06AtanSeries
    q11EdgeS000G026082P06AtanDown_exact q11EdgeS000G026082P06AtanUp_exact q11EdgeS000G026082P06AtanH0_exact q11EdgeS000G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06AtanDown = N3.frac (36405655937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P06AtanUp = N3.frac (18202827969) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P06AtanH0 = N3.frac (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3443b296dff5632f
  have hBridge7 : q11EdgeS000G026082P06AtanP6 = N3.frac (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc9302bb3e43e98d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36405655937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36405655937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (36405655937 : Int) * (1277746885478579026224785265484285093409477220205632389761169071018037435118519588174448180793614771172919846826076792859859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (46517213487306489612404032396928084791083333933845437171148202802368589183910784943873894404807910965842305875228893200396445012332883 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) = N3.frac (46517213487306489612404032396928084791083333933845437171148202802368589183910784943873894404807910965842305875228893200396445012332883) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36405655937 : Int) * (5420337438757069215293906653898931437164885429562259333704268071146388075096279540930900287520215185220378455977063888942215681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) = N3.frac (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat)) = N3.frac (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((46517213487306489612404032396928084791083333933845437171148202802368589183910784943873894404807910965842305875228893200396445012332883 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) - ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat))) = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((46517213487306489612404032396928084791083333933845437171148202802368589183910784943873894404807910965842305875228893200396445012332883 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (197330939857829670778484543974439437473377753686668061823204451106570041422234871115902664559115328965335825589228289104297482956932148097 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (731066185737298847820000232056297357441442398487488942901983512748017109727028316529057378021350235236451887083077697770932870484280737581854170440333177118319 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) + ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat))) = N3.frac (731066185737298847820000232056297357441442398487488942901983512748017109727028316529057378021350235236451887083077697770932870484280737581854170440333177118319) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18202827969 : Int) * 1099511627776 - (36405655937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P06AtanUp - q11EdgeS000G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((731066185737298847820000232056297357441442398487488942901983512748017109727028316529057378021350235236451887083077697770932870484280737581854170440333177118319 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) + ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P06AtanUp - q11EdgeS000G026082P06AtanDown)) = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P06AtanSeries.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_673c50019e74eafd
  have hBridge52 : q11EdgeS000G026082P06AtanSeries.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b464d8b49e8c9921
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) - ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat))) = q11EdgeS000G026082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanH0) + ((q11EdgeS000G026082P06AtanDown * q11EdgeS000G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P06AtanUp - q11EdgeS000G026082P06AtanDown)) = q11EdgeS000G026082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba28c7544aa8e4e1 : q11EdgeS000G026082P06AtanShifted.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f79f6cd4fa6b713 : q11EdgeS000G026082P06AtanShifted.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanShifted_exact : atanS q11EdgeS000G026082P06AtanReduced = q11EdgeS000G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P06AtanReduced q11EdgeS000G026082P06AtanRatio q11EdgeS000G026082P06AtanIndex q11EdgeS000G026082P06AtanSeries q11EdgeS000G026082P06AtanShifted
    q11EdgeS000G026082P06AtanIndex_exact q11EdgeS000G026082P06AtanRatio_exact q11EdgeS000G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06AtanSeries.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_673c50019e74eafd
  have hBridge5 : q11EdgeS000G026082P06AtanSeries.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b464d8b49e8c9921
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P06AtanSeries.lo) = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P06AtanSeries.hi) = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P06AtanShifted.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba28c7544aa8e4e1
  have hBridge17 : q11EdgeS000G026082P06AtanShifted.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f79f6cd4fa6b713
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P06AtanSeries.lo) = q11EdgeS000G026082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P06AtanSeries.hi) = q11EdgeS000G026082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d7444ceec0539ba7 : q11EdgeS000G026082P06AtanPositive.lo = N3.frac (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14e03d8e0bf87ec2 : q11EdgeS000G026082P06AtanPositive.hi = N3.frac (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P06AtanPositive_exact : atanP q11EdgeS000G026082P06AtanMagnitude = q11EdgeS000G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P06AtanMagnitude q11EdgeS000G026082P06AtanReduced q11EdgeS000G026082P06AtanShifted q11EdgeS000G026082P06AtanPositive
    q11EdgeS000G026082P06AtanReduced_exact q11EdgeS000G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06AtanMagnitude = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (1 : Int) * 3103414870000000000 < (93728313568571131123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90624898698571131122 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P06AtanShifted.lo = N3.frac (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba28c7544aa8e4e1
  have hBridge24 : q11EdgeS000G026082P06AtanShifted.hi = N3.frac (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f79f6cd4fa6b713
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (731066185757387299741283642065237935615161423664981171950032602103795784762217583668362569786824405009665457917491184072699122102612945305350390556279154400879 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P06AtanShifted.hi) = N3.frac (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (731066185737298847624642601597045983370742699952793899803339536598215728522055909933553037013337712831708249169553522095250403150944731368599662312970350502289 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P06AtanShifted.lo) = N3.frac (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P06AtanPositive.lo = N3.frac (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7444ceec0539ba7
  have hBridge46 : q11EdgeS000G026082P06AtanPositive.hi = N3.frac (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e03d8e0bf87ec2
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P06AtanShifted.hi) = q11EdgeS000G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P06AtanShifted.lo) = q11EdgeS000G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P06AtanValue_exact : atanI q11EdgeS000G026082P06AtanArgument = q11EdgeS000G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P06AtanArgument q11EdgeS000G026082P06AtanMagnitude q11EdgeS000G026082P06AtanPositive q11EdgeS000G026082P06AtanValue
    q11EdgeS000G026082P06AtanMagnitude_exact q11EdgeS000G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06AtanArgument = N3.frac (93728313568571131123) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (0 : Int) * 3103414870000000000 ≤ (93728313568571131123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93728313568571131123 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P06AtanPositive.lo = N3.frac (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7444ceec0539ba7
  have hBridge10 : q11EdgeS000G026082P06AtanPositive.hi = N3.frac (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e03d8e0bf87ec2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1690716465601 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254340566834621538883336856600762071414208763477447012974419069864255130464208872061658615374065786760242303031985329669788401039143948862673500963686114148587535535676850176 rfl
  have hInt13 : (647809532771301894025106075899585219722274342829458972440412151323057151678162313502662326032490866414907396015583609920867133123072896138868440121701178839263467603221749901 : Int) * 1099511627776 < ((1690716465601 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166944804401611919787360657380949939476073067848295425432080529209717289133072743151818245508278078265076813215231651469097859878311501223289880537066577051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P06AtanPositive.lo) = N3.frac (1690716465601) 1099511627776 := root129_rdn_cert (1690716465601 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1690716465603 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254340573247608814642973730822787436985280014667641208181328414552227023610534056127695344875837229342755836958852991794327678869962746511194032078193163363696921888300204031 rfl
  have hInt17 : (647809532771685050844012449358934721065699903834429698177593149284037290113789203773552694660733292026717677520540404891010374497301920305746624024923343859365487574690357107 : Int) * 1099511627776 ≤ (1690716465603 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166944797988624644027723783158924573905001816658101230225171184521745395986747559085781516006506635682563279288363989344558582047492703574769349422559527836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G026082P06AtanPositive.hi) = N3.frac (1690716465603) 1099511627776 := root129_rup_cert (1690716465603 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P06AtanValue.lo = N3.frac (1690716465601) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082P06AtanValue.hi = N3.frac (1690716465603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690716465601 : Int) * 1099511627776 = (1690716465601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P06AtanPositive.lo) = q11EdgeS000G026082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690716465603 : Int) * 1099511627776 = (1690716465603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P06AtanPositive.hi) = q11EdgeS000G026082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P06 : EV := ⟨⟨((-469935948755 : Rat) / 549755813888), ((-234967974377 : Rat) / 274877906944)⟩, ⟨((749492996969 : Rat) / 2199023255552), ((749492996971 : Rat) / 2199023255552)⟩, ⟨((1690716465601 : Rat) / 1099511627776), ((1690716465603 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082P06AtU_exact : edge q11EdgeS000G026082P06U q11EdgeS000G026082Y = q11EdgeS000G026082P06 := by
  refine q11Edge082_exact q11EdgeS000G026082P06U q11EdgeS000G026082Y q11EdgeS000G026082P06LogArgument q11EdgeS000G026082P06AtanArgument q11EdgeS000G026082P06LogValue q11EdgeS000G026082P06AtanValue q11EdgeS000G026082P06
    q11EdgeS000G026082P06LogArgument_exact q11EdgeS000G026082P06AtanArgument_exact q11EdgeS000G026082P06LogValue_exact q11EdgeS000G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P06U = N3.frac (281184940705713393369) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (281184940705713393369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281184940705713393369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P06LogValue.lo = N3.frac (749492996969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P06LogValue.hi = N3.frac (749492996971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749492996969 : Int) * (2199023255552 : Int) = (749492996969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) = N3.frac (749492996969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749492996971 : Int) * (2199023255552 : Int) = (749492996971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) = N3.frac (749492996971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P06AtanValue.lo = N3.frac (1690716465601) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082P06AtanValue.hi = N3.frac (1690716465603) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749492996969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449530258583 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449530258583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (25881552431084859377246535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281184940705713393369 : Int) * (-1449530258583 : Int) * (25881552431084859377246535680000 : Int) = (-23975651753576368093861939266831 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (-23975651753576368093861939266831) (25881552431084859377246535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1690716465601 : Int) * (343739368225345788604055552 : Int) = (24595287282656188532203125 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.lo) = N3.frac (24595287282656188532203125) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25881552431084859377246535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-23975651753576368093861939266831 : Int) * 343739368225345788604055552 + (24595287282656188532203125 : Int) * 25881552431084859377246535680000) * (439986391328442609413191106560000 : Int) = (-376104112088998336274432967536127 : Int) * 25881552431084859377246535680000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.lo)) = N3.frac (-376104112088998336274432967536127) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749492996971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449530258581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449530258581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (281184940705713393369 : Int) * (-1449530258581 : Int) * (439986391328442609413191106560000 : Int) = (-407586079810235887714241540749389 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (-407586079810235887714241540749389) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1690716465603 : Int) * (343739368225345788604055552 : Int) = (24595287282685283046609375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.hi) = N3.frac (24595287282685283046609375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407586079810235887714241540749389 : Int) * 343739368225345788604055552 + (24595287282685283046609375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-376104112088398725414581540749389 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.hi)) = N3.frac (-376104112088398725414581540749389) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-939871897510 : Int) * 439986391328442609413191106560000 ≤ (-376104112088998336274432967536127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219044443854093359758646808936448 rfl
  have hInt80 : (-376104112088998336274432967536127 : Int) * 1099511627776 < ((-939871897510 : Int)+1) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220941947474349249654544297623551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.lo))) = N3.frac (-939871897510) 1099511627776 := root129_rdn_cert (-939871897510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-939871897508 : Int)-1) * 439986391328442609413191106560000 < (-376104112088398725414581540749389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438337165073060022147843291611135 rfl
  have hInt84 : (-376104112088398725414581540749389 : Int) * 1099511627776 ≤ (-939871897508 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1649226255382587265347814948864 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.hi))) = N3.frac (-939871897508) 1099511627776 := root129_rup_cert (-939871897508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P06.g.lo = N3.frac (-469935948755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-939871897510 : Int) * 549755813888 = (-469935948755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.lo))) = q11EdgeS000G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P06.g.hi = N3.frac (-234967974377) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-939871897508 : Int) * 274877906944 = (-234967974377 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P06AtanValue.hi))) = q11EdgeS000G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P06.l.lo = N3.frac (749492996969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749492996969 : Int) * 2199023255552 = (749492996969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.lo) = q11EdgeS000G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P06.l.hi = N3.frac (749492996971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749492996971 : Int) * 2199023255552 = (749492996971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P06LogValue.hi) = q11EdgeS000G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P06.a.lo = N3.frac (1690716465601) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690716465601 : Int) * 1099511627776 = (1690716465601 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082P06AtanValue.lo = q11EdgeS000G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P06.a.hi = N3.frac (1690716465603) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690716465603 : Int) * 1099511627776 = (1690716465603 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082P06AtanValue.hi = q11EdgeS000G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P06_exact : edge (q11EdgeS000G026082X - pinnedEdge 6) q11EdgeS000G026082Y = q11EdgeS000G026082P06 := by
  rw [q11EdgeS000G026082P06U_exact]
  exact q11EdgeS000G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
