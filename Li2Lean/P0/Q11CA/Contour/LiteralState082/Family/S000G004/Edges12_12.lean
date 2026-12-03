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
def q11EdgeS000G004082F03U : Rat := ((295321995248937999141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082F03LogArgument : Rat := ((87215237055569978826451940006324516737881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082F03AtanArgument : Rat := ((98440665082979333047 : Rat) / 131731105000000000)
theorem q11EdgeS000G004082F03U_exact : q11EdgeS000G004082X + frequencyEdge 3 = q11EdgeS000G004082F03U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 2 + (7 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (295321995248937999141 : Int) * 50000595632258045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G004082X + frequencyEdge 3) = N3.frac (295321995248937999141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082F03U = N3.frac (295321995248937999141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (295321995248937999141 : Int) * 50000595632258045000 = (295321995248937999141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X + frequencyEdge 3) = q11EdgeS000G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082F03LogArgument_exact : q11EdgeS000G004082F03U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082F03LogArgument := by
  have hBridge1 : q11EdgeS000G004082F03U = N3.frac (295321995248937999141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295321995248937999141 : Int) * (295321995248937999141 : Int) * (2500059563580582286823785467222025000000 : Int) = (87215080877813758137226940006324516737881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082F03U * q11EdgeS000G004082F03U) = N3.frac (87215080877813758137226940006324516737881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03U ^ 2) = (q11EdgeS000G004082F03U * q11EdgeS000G004082F03U) := pow_two q11EdgeS000G004082F03U
  have hBridge8 : (q11EdgeS000G004082F03U ^ 2) = N3.frac (87215080877813758137226940006324516737881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87215080877813758137226940006324516737881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082F03U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082F03LogArgument = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 = (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082F03U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082F03AtanArgument_exact : q11EdgeS000G004082F03U / q11EdgeS000G004082Y = q11EdgeS000G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G004082F03U = N3.frac (295321995248937999141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295321995248937999141 : Int) * 10000119126451609 * (131731105000000000 : Int) = (98440665082979333047 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082F03U / q11EdgeS000G004082Y) = N3.frac (98440665082979333047) (131731105000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082F03AtanArgument = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hInt10 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98440665082979333047 : Int) * 131731105000000000 = (98440665082979333047 : Int) * 131731105000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082F03U / q11EdgeS000G004082Y) = q11EdgeS000G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082F03LogK : Int := 5
def q11EdgeS000G004082F03LogDown : Rat := ((1198648532453 : Rat) / 1099511627776)
def q11EdgeS000G004082F03LogUp : Rat := ((599324266227 : Rat) / 549755813888)
def q11EdgeS000G004082F03LogY : Rat := ((99136904677 : Rat) / 2298160160229)
theorem q11EdgeS000G004082F03LogK_exact : logRed q11EdgeS000G004082F03LogArgument = q11EdgeS000G004082F03LogK := by
  have hBridge1 : q11EdgeS000G004082F03LogArgument = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1219629585467982203240206689830118844521 : Int) * 87215237055569978826451940006324516737881 + (-42547099663590903649018302183317343592958 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082F03LogArgument.num = (87215237055569978826451940006324516737881 : Int) ∧ q11EdgeS000G004082F03LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (1219629585467982203240206689830118844521) (-42547099663590903649018302183317343592958) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 87215237055569978826451940006324516737881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (87215237055569978826451940006324516737881 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 87215237055569978826451940006324516737881 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160003812069157266356722269902209600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87215237055569978826451940006324516737881 : Int) * 1 * (160003812069157266356722269902209600000000 : Int) = (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082F03LogArgument / pow2z (6 : Int)) = N3.frac (87215237055569978826451940006324516737881) (160003812069157266356722269902209600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160003812069157266356722269902209600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160003812069157266356722269902209599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (87215237055569978826451940006324516737881 : Int) * 3 ≤ (4 : Int) * 160003812069157266356722269902209600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378369537109919128947533259589864849786357 rfl
  have hBridge42 : (q11EdgeS000G004082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (160003812069157266356722269902209600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160003812069157266356722269902209599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (87215237055569978826451940006324516737881 : Int) * 3 < (2 : Int) * 160003812069157266356722269902209600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58361912971604596234088719785445649786356 rfl
  have hBridge46 : (q11EdgeS000G004082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 87215237055569978826451940006324516737881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G004082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G004082F03LogDown_exact : rdn (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK) = q11EdgeS000G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogArgument = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80001906034578633178361134951104800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87215237055569978826451940006324516737881 : Int) * 1 * (80001906034578633178361134951104800000000 : Int) = (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK) = N3.frac (87215237055569978826451940006324516737881) (80001906034578633178361134951104800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80001906034578633178361134951104800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198648532453 : Int) * 80001906034578633178361134951104800000000 ≤ (87215237055569978826451940006324516737881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48977455476837358193710702360021430982656 rfl
  have hInt18 : (87215237055569978826451940006324516737881 : Int) * 1099511627776 < ((1198648532453 : Int)+1) * 80001906034578633178361134951104800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31024450557741274984650432591083369017343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK)) = N3.frac (1198648532453) 1099511627776 := root129_rdn_cert (1198648532453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F03LogDown = N3.frac (1198648532453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198648532453 : Int) * 1099511627776 = (1198648532453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK)) = q11EdgeS000G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F03LogUp_exact : rup (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK) = q11EdgeS000G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogArgument = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80001906034578633178361134951104800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87215237055569978826451940006324516737881 : Int) * 1 * (80001906034578633178361134951104800000000 : Int) = (87215237055569978826451940006324516737881 : Int) * 2500059563580582286823785467222025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK) = N3.frac (87215237055569978826451940006324516737881) (80001906034578633178361134951104800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80001906034578633178361134951104800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198648532454 : Int)-1) * 80001906034578633178361134951104800000000 < (87215237055569978826451940006324516737881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48977455476837358193710702360021430982655 rfl
  have hInt18 : (87215237055569978826451940006324516737881 : Int) * 1099511627776 ≤ (1198648532454 : Int) * 80001906034578633178361134951104800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31024450557741274984650432591083369017344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK)) = N3.frac (1198648532454) 1099511627776 := root129_rup_cert (1198648532454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F03LogUp = N3.frac (599324266227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198648532454 : Int) * 549755813888 = (599324266227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082F03LogArgument / pow2z q11EdgeS000G004082F03LogK)) = q11EdgeS000G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F03LogY_exact : logCoordinate q11EdgeS000G004082F03LogDown = q11EdgeS000G004082F03LogY := by
  have hBridge1 : q11EdgeS000G004082F03LogDown = N3.frac (1198648532453) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198648532453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99136904677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082F03LogDown - (1 : Rat)) = N3.frac (99136904677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198648532453 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298160160229 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082F03LogDown + (1 : Rat)) = N3.frac (2298160160229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99136904677 : Int) * 1099511627776 * (2298160160229 : Int) = (99136904677 : Int) * 1099511627776 * (2298160160229 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082F03LogDown - (1 : Rat)) / (q11EdgeS000G004082F03LogDown + (1 : Rat))) = N3.frac (99136904677) (2298160160229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082F03LogDown = ((q11EdgeS000G004082F03LogDown - (1 : Rat)) / (q11EdgeS000G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082F03LogDown = N3.frac (99136904677) (2298160160229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt23 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99136904677 : Int) * 2298160160229 = (99136904677 : Int) * 2298160160229 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082F03LogDown = q11EdgeS000G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082F03LogH0 : Rat := ((175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268 : Rat) / 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265)
def q11EdgeS000G004082F03LogH1 : Rat := ((11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307 : Rat) / 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665)
def q11EdgeS000G004082F03LogH2 : Rat := ((1262140408649605318692951873542324140706968446633218977869295004599391624288 : Rat) / 6302313025238205137026564260691557633142074775873955378621913603417571024065)
def q11EdgeS000G004082F03LogH3 : Rat := ((34142900169141438525258152647632843668439823570255 : Rat) / 238654365188294776560617125694768750075329316935893)
def q11EdgeS000G004082F03LogH4 : Rat := ((718338203401506688233652 : Rat) / 6455215704744623609628539)
def q11EdgeS000G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F03LogP1 : Rat := ((9828125868936584474329 : Rat) / 5281540122063782953332441)
def q11EdgeS000G004082F03LogP2 : Rat := ((96592058095660493624317244162698129260000241 : Rat) / 27894666060969519338253949756531412346467063018481)
def q11EdgeS000G004082F03LogP3 : Rat := ((949318904903786337890681793411069306991066637401623207483398313289 : Rat) / 147326797992581418787633969730451996618905644111339216643109668651319842121)
def q11EdgeS000G004082F03LogP4 : Rat := ((9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081 : Rat) / 778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361)
def q11EdgeS000G004082F03LogP5 : Rat := ((91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649 : Rat) / 4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201)
def q11EdgeS000G004082F03LogP6 : Rat := ((901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521 : Rat) / 21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641)
theorem q11EdgeS000G004082F03LogH6_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 6 0 = q11EdgeS000G004082F03LogH6 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082F03LogH5_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 5 1 = q11EdgeS000G004082F03LogH5 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281540122063782953332441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH6)) = q11EdgeS000G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 5 0 q11EdgeS000G004082F03LogH6 q11EdgeS000G004082F03LogH5 q11EdgeS000G004082F03LogH6_exact hBridge32
theorem q11EdgeS000G004082F03LogH4_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 4 2 = q11EdgeS000G004082F03LogH4 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH4 = N3.frac (718338203401506688233652) (6455215704744623609628539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58096941342701612486656851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (1 : Int) * (58096941342701612486656851 : Int) = (9828125868936584474329 : Int) * 5281540122063782953332441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH5) = N3.frac (9828125868936584474329) (58096941342701612486656851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58096941342701612486656851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6455215704744623609628539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58096941342701612486656851 + (9828125868936584474329 : Int) * 9) * (6455215704744623609628539 : Int) = (718338203401506688233652 : Int) * 9 * 58096941342701612486656851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH5)) = N3.frac (718338203401506688233652) (6455215704744623609628539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6455215704744623609628539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6455215704744623609628539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (718338203401506688233652 : Int) * 6455215704744623609628539 = (718338203401506688233652 : Int) * 6455215704744623609628539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH5)) = q11EdgeS000G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 4 1 q11EdgeS000G004082F03LogH5 q11EdgeS000G004082F03LogH4 q11EdgeS000G004082F03LogH5_exact hBridge32
theorem q11EdgeS000G004082F03LogH3_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 3 3 = q11EdgeS000G004082F03LogH3 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH3 = N3.frac (34142900169141438525258152647632843668439823570255) (238654365188294776560617125694768750075329316935893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH4 = N3.frac (718338203401506688233652) (6455215704744623609628539) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6455215704744623609628539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34093480741184968080088160813538392867904188133699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (718338203401506688233652 : Int) * (34093480741184968080088160813538392867904188133699 : Int) = (7059918279495777881427404870635828647947919508 : Int) * 5281540122063782953332441 * 6455215704744623609628539 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH4) = N3.frac (7059918279495777881427404870635828647947919508) (34093480741184968080088160813538392867904188133699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34093480741184968080088160813538392867904188133699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238654365188294776560617125694768750075329316935893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34093480741184968080088160813538392867904188133699 + (7059918279495777881427404870635828647947919508 : Int) * 7) * (238654365188294776560617125694768750075329316935893 : Int) = (34142900169141438525258152647632843668439823570255 : Int) * 7 * 34093480741184968080088160813538392867904188133699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH4)) = N3.frac (34142900169141438525258152647632843668439823570255) (238654365188294776560617125694768750075329316935893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238654365188294776560617125694768750075329316935893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238654365188294776560617125694768750075329316935893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34142900169141438525258152647632843668439823570255 : Int) * 238654365188294776560617125694768750075329316935893 = (34142900169141438525258152647632843668439823570255 : Int) * 238654365188294776560617125694768750075329316935893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH4)) = q11EdgeS000G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 3 2 q11EdgeS000G004082F03LogH4 q11EdgeS000G004082F03LogH3 q11EdgeS000G004082F03LogH4_exact hBridge32
theorem q11EdgeS000G004082F03LogH2_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 2 4 = q11EdgeS000G004082F03LogH2 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH2 = N3.frac (1262140408649605318692951873542324140706968446633218977869295004599391624288) (6302313025238205137026564260691557633142074775873955378621913603417571024065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH3 = N3.frac (34142900169141438525258152647632843668439823570255) (238654365188294776560617125694768750075329316935893) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238654365188294776560617125694768750075329316935893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1260462605047641027405312852138311526628414955174791075724382720683514204813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (34142900169141438525258152647632843668439823570255 : Int) * (1260462605047641027405312852138311526628414955174791075724382720683514204813 : Int) = (335560720392858257527804280802522815710698291685580428982456783175483895 : Int) * 5281540122063782953332441 * 238654365188294776560617125694768750075329316935893 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH3) = N3.frac (335560720392858257527804280802522815710698291685580428982456783175483895) (1260462605047641027405312852138311526628414955174791075724382720683514204813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1260462605047641027405312852138311526628414955174791075724382720683514204813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6302313025238205137026564260691557633142074775873955378621913603417571024065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1260462605047641027405312852138311526628414955174791075724382720683514204813 + (335560720392858257527804280802522815710698291685580428982456783175483895 : Int) * 5) * (6302313025238205137026564260691557633142074775873955378621913603417571024065 : Int) = (1262140408649605318692951873542324140706968446633218977869295004599391624288 : Int) * 5 * 1260462605047641027405312852138311526628414955174791075724382720683514204813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH3)) = N3.frac (1262140408649605318692951873542324140706968446633218977869295004599391624288) (6302313025238205137026564260691557633142074775873955378621913603417571024065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6302313025238205137026564260691557633142074775873955378621913603417571024065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6302313025238205137026564260691557633142074775873955378621913603417571024065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1262140408649605318692951873542324140706968446633218977869295004599391624288 : Int) * 6302313025238205137026564260691557633142074775873955378621913603417571024065 = (1262140408649605318692951873542324140706968446633218977869295004599391624288 : Int) * 6302313025238205137026564260691557633142074775873955378621913603417571024065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH3)) = q11EdgeS000G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 2 3 q11EdgeS000G004082F03LogH3 q11EdgeS000G004082F03LogH2 q11EdgeS000G004082F03LogH3_exact hBridge32
theorem q11EdgeS000G004082F03LogH1_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 1 5 = q11EdgeS000G004082F03LogH1 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH1 = N3.frac (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307) (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH2 = N3.frac (1262140408649605318692951873542324140706968446633218977869295004599391624288) (6302313025238205137026564260691557633142074775873955378621913603417571024065) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6302313025238205137026564260691557633142074775873955378621913603417571024065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (1262140408649605318692951873542324140706968446633218977869295004599391624288 : Int) * (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) = (12404474800479378091801064099801741527961961736672679617522900843883320146079976723650981948902752 : Int) * 5281540122063782953332441 * 6302313025238205137026564260691557633142074775873955378621913603417571024065 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH2) = N3.frac (12404474800479378091801064099801741527961961736672679617522900843883320146079976723650981948902752) (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 + (12404474800479378091801064099801741527961961736672679617522900843883320146079976723650981948902752 : Int) * 3) * (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) = (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307 : Int) * 3 * 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH2)) = N3.frac (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307) (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307 : Int) * 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 = (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307 : Int) * 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH2)) = q11EdgeS000G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 1 4 q11EdgeS000G004082F03LogH2 q11EdgeS000G004082F03LogH1 q11EdgeS000G004082F03LogH2_exact hBridge32
theorem q11EdgeS000G004082F03LogH0_exact : hsum (q11EdgeS000G004082F03LogY ^ 2) 0 6 = q11EdgeS000G004082F03LogH0 := by
  have hBridge1 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt2 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge6 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge8 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F03LogH0 = N3.frac (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268) (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F03LogH1 = N3.frac (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307) (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665) := rfl
  have hInt19 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9828125868936584474329 : Int) * (11107710843000732436774304537145224130882842719237508431584448325934733321327818706112264479534300307 : Int) * (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) = (109167980280762894725698591337484985396724203603269410995205471588723673630940537398874851570516981607331492907756418319003 : Int) * 5281540122063782953332441 * 33285919104600759176047510419136267168064642272502507255900776275272550003545216188165840492756192665 := rfl
  have hBridge23 : ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH1) = N3.frac (109167980280762894725698591337484985396724203603269410995205471588723673630940537398874851570516981607331492907756418319003) (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 + (109167980280762894725698591337484985396724203603269410995205471588723673630940537398874851570516981607331492907756418319003 : Int) * 1) * (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) = (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268 : Int) * 1 * 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH1)) = N3.frac (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268) (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268 : Int) * 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 = (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268 : Int) * 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F03LogY ^ 2) * q11EdgeS000G004082F03LogH1)) = q11EdgeS000G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 0 5 q11EdgeS000G004082F03LogH1 q11EdgeS000G004082F03LogH0 q11EdgeS000G004082F03LogH1_exact hBridge32
theorem q11EdgeS000G004082F03LogP0_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F03LogP0 := by
  have hBridge1 : q11EdgeS000G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082F03LogP1_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F03LogP1 := by
  have hBridge1 : q11EdgeS000G004082F03LogP1 = N3.frac (9828125868936584474329) (5281540122063782953332441) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9828125868936584474329 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 1 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP0 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9828125868936584474329 : Int) * 5281540122063782953332441 = (9828125868936584474329 : Int) * 5281540122063782953332441 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP0 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 0 q11EdgeS000G004082F03LogP0 q11EdgeS000G004082F03LogP1 q11EdgeS000G004082F03LogP0_exact hBridge19
theorem q11EdgeS000G004082F03LogP2_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F03LogP2 := by
  have hBridge1 : q11EdgeS000G004082F03LogP2 = N3.frac (96592058095660493624317244162698129260000241) (27894666060969519338253949756531412346467063018481) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP1 = N3.frac (9828125868936584474329) (5281540122063782953332441) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27894666060969519338253949756531412346467063018481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9828125868936584474329 : Int) * (9828125868936584474329 : Int) * (27894666060969519338253949756531412346467063018481 : Int) = (96592058095660493624317244162698129260000241 : Int) * 5281540122063782953332441 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP1 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (96592058095660493624317244162698129260000241) (27894666060969519338253949756531412346467063018481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27894666060969519338253949756531412346467063018481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27894666060969519338253949756531412346467063018481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96592058095660493624317244162698129260000241 : Int) * 27894666060969519338253949756531412346467063018481 = (96592058095660493624317244162698129260000241 : Int) * 27894666060969519338253949756531412346467063018481 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP1 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 1 q11EdgeS000G004082F03LogP1 q11EdgeS000G004082F03LogP2 q11EdgeS000G004082F03LogP1_exact hBridge19
theorem q11EdgeS000G004082F03LogP3_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F03LogP3 := by
  have hBridge1 : q11EdgeS000G004082F03LogP3 = N3.frac (949318904903786337890681793411069306991066637401623207483398313289) (147326797992581418787633969730451996618905644111339216643109668651319842121) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP2 = N3.frac (96592058095660493624317244162698129260000241) (27894666060969519338253949756531412346467063018481) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (27894666060969519338253949756531412346467063018481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147326797992581418787633969730451996618905644111339216643109668651319842121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96592058095660493624317244162698129260000241 : Int) * (9828125868936584474329 : Int) * (147326797992581418787633969730451996618905644111339216643109668651319842121 : Int) = (949318904903786337890681793411069306991066637401623207483398313289 : Int) * 27894666060969519338253949756531412346467063018481 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP2 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (949318904903786337890681793411069306991066637401623207483398313289) (147326797992581418787633969730451996618905644111339216643109668651319842121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147326797992581418787633969730451996618905644111339216643109668651319842121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147326797992581418787633969730451996618905644111339216643109668651319842121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (949318904903786337890681793411069306991066637401623207483398313289 : Int) * 147326797992581418787633969730451996618905644111339216643109668651319842121 = (949318904903786337890681793411069306991066637401623207483398313289 : Int) * 147326797992581418787633969730451996618905644111339216643109668651319842121 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP2 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 2 q11EdgeS000G004082F03LogP2 q11EdgeS000G004082F03LogP3 q11EdgeS000G004082F03LogP2_exact hBridge19
theorem q11EdgeS000G004082F03LogP4_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F03LogP4 := by
  have hBridge1 : q11EdgeS000G004082F03LogP4 = N3.frac (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081) (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP3 = N3.frac (949318904903786337890681793411069306991066637401623207483398313289) (147326797992581418787633969730451996618905644111339216643109668651319842121) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (147326797992581418787633969730451996618905644111339216643109668651319842121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949318904903786337890681793411069306991066637401623207483398313289 : Int) * (9828125868936584474329 : Int) * (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 : Int) = (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081 : Int) * 147326797992581418787633969730451996618905644111339216643109668651319842121 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP3 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081) (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081 : Int) * 778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 = (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081 : Int) * 778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP3 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 3 q11EdgeS000G004082F03LogP3 q11EdgeS000G004082F03LogP4 q11EdgeS000G004082F03LogP3_exact hBridge19
theorem q11EdgeS000G004082F03LogP5_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F03LogP5 := by
  have hBridge1 : q11EdgeS000G004082F03LogP5 = N3.frac (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649) (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP4 = N3.frac (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081) (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9330025687155451906088292957575038395729052586656683821946527065615354568098303320058081 : Int) * (9828125868936584474329 : Int) * (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 : Int) = (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649 : Int) * 778112394653004759959552191616172479253459170006552117670407757084293376706251806996084582947547361 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP4 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649) (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649 : Int) * 4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 = (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649 : Int) * 4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP4 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 4 q11EdgeS000G004082F03LogP4 q11EdgeS000G004082F03LogP5 q11EdgeS000G004082F03LogP4_exact hBridge19
theorem q11EdgeS000G004082F03LogP6_exact : (q11EdgeS000G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F03LogP6 := by
  have hBridge1 : q11EdgeS000G004082F03LogP6 = N3.frac (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521) (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641) := rfl
  have hBridge2 : q11EdgeS000G004082F03LogP5 = N3.frac (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649) (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201) := rfl
  have hBridge3 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hInt4 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge8 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge10 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge9.trans hBridge8
  have hInt11 : (4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91696666813775329419136814639075606342489292480488752101156816703308546254015430175846407386752701235133502649 : Int) * (9828125868936584474329 : Int) * (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 : Int) = (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521 : Int) * 4109631831834973214138900513677962927993972027095612868863769884490295485104340053542346750000507799724471411631602625238201 * 5281540122063782953332441 := rfl
  have hBridge15 : (q11EdgeS000G004082F03LogP5 * (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521) (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521 : Int) * 21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 = (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521 : Int) * 21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 := rfl
  have hBridge19 : (q11EdgeS000G004082F03LogP5 * (q11EdgeS000G004082F03LogY ^ 2)) = q11EdgeS000G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03LogY ^ 2) 5 q11EdgeS000G004082F03LogP5 q11EdgeS000G004082F03LogP6 q11EdgeS000G004082F03LogP5_exact hBridge19
def q11EdgeS000G004082F03LogPositive : QI := ⟨((3905536215415 : Rat) / 1099511627776), ((3905536215417 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F03LogPositive_exact : logPos q11EdgeS000G004082F03LogArgument q11EdgeS000G004082F03LogK = q11EdgeS000G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082F03LogArgument q11EdgeS000G004082F03LogK q11EdgeS000G004082F03LogDown q11EdgeS000G004082F03LogUp q11EdgeS000G004082F03LogY q11EdgeS000G004082F03LogH0 q11EdgeS000G004082F03LogP6 q11EdgeS000G004082F03LogPositive
    q11EdgeS000G004082F03LogDown_exact q11EdgeS000G004082F03LogUp_exact q11EdgeS000G004082F03LogY_exact q11EdgeS000G004082F03LogH0_exact q11EdgeS000G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03LogDown = N3.frac (1198648532453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082F03LogUp = N3.frac (599324266227) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082F03LogY = N3.frac (99136904677) (2298160160229) := rfl
  have hBridge7 : q11EdgeS000G004082F03LogH0 = N3.frac (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268) (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265) := rfl
  have hBridge8 : q11EdgeS000G004082F03LogP6 = N3.frac (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521) (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198648532453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198648532452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298160160229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298160160228 rfl
  have hInt15 : (0 : Int) * 2298160160229 ≤ (99136904677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99136904677 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99136904677 : Int) * (175910085230999061499556442787561454682916638696026708801278694974784697203094376161154819157147795080931941879370757609064268 : Int) * (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) = (17439181351268499485357987746411684094179762070745249409078402919426189445221475678923186497021334444139079422419683029831076767882781436 : Int) * 2298160160229 * 175800917250718298604830744196223969697519914492423439390283489503195973529463435623755944305577278099324610386463001190745265 := rfl
  have hBridge21 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0) = N3.frac (17439181351268499485357987746411684094179762070745249409078402919426189445221475678923186497021334444139079422419683029831076767882781436) (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17439181351268499485357987746411684094179762070745249409078402919426189445221475678923186497021334444139079422419683029831076767882781436 : Int) * (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) = (34878362702536998970715975492823368188359524141490498818156805838852378890442951357846372994042668888278158844839366059662153535765562872 : Int) * 1 * 404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) = N3.frac (34878362702536998970715975492823368188359524141490498818156805838852378890442951357846372994042668888278158844839366059662153535765562872) (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49881992372169590703500261954090958965584901416611302882268450884104712016094826800151481283205460918813428877652265609321981399934557651326312244544204905868789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99136904677 : Int) * (901206383207724128289941168425351112754074021569276662143568353341980356029426789730794089009310415022856089102711724936650193997521 : Int) * (49881992372169590703500261954090958965584901416611302882268450884104712016094826800151481283205460918813428877652265609321981399934557651326312244544204905868789 : Int) = (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 2298160160229 * 21705185406746892368613344860037301748645907827490748072916323453891426759897225819167893229258666362623392740657164934802233552714988396524365778641 := rfl
  have hBridge31 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) = N3.frac (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717) (49881992372169590703500261954090958965584901416611302882268450884104712016094826800151481283205460918813428877652265609321981399934557651326312244544204905868789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298160160229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99136904677 : Int) * (99136904677 : Int) * (5281540122063782953332441 : Int) = (9828125868936584474329 : Int) * 2298160160229 * 2298160160229 := rfl
  have hBridge36 : (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) = N3.frac (9828125868936584474329) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082F03LogY ^ 2) = (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogY) := pow_two q11EdgeS000G004082F03LogY
  have hBridge38 : (q11EdgeS000G004082F03LogY ^ 2) = N3.frac (9828125868936584474329) (5281540122063782953332441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281540122063782953332441 - (9828125868936584474329 : Int) * 1) * (5281540122063782953332441 : Int) = (5271711996194846368858112 : Int) * 1 * 5281540122063782953332441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2)) = N3.frac (5271711996194846368858112) (5281540122063782953332441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49881992372169590703500261954090958965584901416611302882268450884104712016094826800151481283205460918813428877652265609321981399934557651326312244544204905868789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281540122063782953332441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49789169731747150524385750924915896384057036283025743089453500038868144605750690624399764995348348779546894302898369908171180336997955583893264523154192752181248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271711996194846368858112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 5281540122063782953332441 * (49789169731747150524385750924915896384057036283025743089453500038868144605750690624399764995348348779546894302898369908171180336997955583893264523154192752181248 : Int) = (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 49881992372169590703500261954090958965584901416611302882268450884104712016094826800151481283205460918813428877652265609321981399934557651326312244544204905868789 * (5271711996194846368858112 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))) = N3.frac (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717) (49789169731747150524385750924915896384057036283025743089453500038868144605750690624399764995348348779546894302898369908171180336997955583893264523154192752181248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49789169731747150524385750924915896384057036283025743089453500038868144605750690624399764995348348779546894302898369908171180336997955583893264523154192752181248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * (24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 : Int) = (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 1 * 49789169731747150524385750924915896384057036283025743089453500038868144605750690624399764995348348779546894302898369908171180336997955583893264523154192752181248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2)))) = N3.frac (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717) (24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G004082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((599324266227 : Int) * 1099511627776 - (1198648532453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198648532453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198648532453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198648532453 : Int) = (1 : Int) * 1099511627776 * (1198648532453 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) / q11EdgeS000G004082F03LogDown) = N3.frac (1) (1198648532453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((34878362702536998970715975492823368188359524141490498818156805838852378890442951357846372994042668888278158844839366059662153535765562872 : Int) * 24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 - (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685) * (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) = (827409073799696363047326351209988665836421223368046214176519286199286336882055550661260370322855699024009645120713185912248540399396043971526005723922857871778443 : Int) * 404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 * 24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) = N3.frac (827409073799696363047326351209988665836421223368046214176519286199286336882055550661260370322855699024009645120713185912248540399396043971526005723922857871778443) (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((827409073799696363047326351209988665836421223368046214176519286199286336882055550661260370322855699024009645120713185912248540399396043971526005723922857871778443 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) * (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Int) = (649346558522348609952770474745780866553057790237329228185043714165894140441184620995185997482512322385882964610831704218061463335455111923636411516268950219770478772074063754783 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogK : Rat) * L2.lo)) = N3.frac (649346558522348609952770474745780866553057790237329228185043714165894140441184620995185997482512322385882964610831704218061463335455111923636411516268950219770478772074063754783) (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((34878362702536998970715975492823368188359524141490498818156805838852378890442951357846372994042668888278158844839366059662153535765562872 : Int) * 24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 + (89342811306368080396392816632122035455356515219715422406767670333897760938095805860491856093631059979624192881664550737254934146025796951305717 : Int) * 404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685) * (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) = (827409073799696431841291057113410571058890030102013514801036005380161590093161707762536292656626211602738837216629370222877059281100111657825298163786510377180533 : Int) * 404018664157315935287020090235419390016822807353826230675689174302398098134059331865487787524096677575085539182436808429103356004323065685 * 24894584865873575262192875462457948192028518141512871544726750019434072302875345312199882497674174389773447151449184954085590168498977791946632261577096376090624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) = N3.frac (827409073799696431841291057113410571058890030102013514801036005380161590093161707762536292656626211602738837216629370222877059281100111657825298163786510377180533) (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198648532453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((827409073799696431841291057113410571058890030102013514801036005380161590093161707762536292656626211602738837216629370222877059281100111657825298163786510377180533 : Int) * 1198648532453 + (1 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) * (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) = (827409073807692449784721976317648207128114916880227252081908621137458912524143027961051723613053949953602467746751733500557614303490662409969536354183854909578613 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 * 1198648532453 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) / q11EdgeS000G004082F03LogDown)) = N3.frac (827409073807692449784721976317648207128114916880227252081908621137458912524143027961051723613053949953602467746751733500557614303490662409969536354183854909578613) (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((827409073807692449784721976317648207128114916880227252081908621137458912524143027961051723613053949953602467746751733500557614303490662409969536354183854909578613 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240) * (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Int) = (649346558522501123204748732897301904106299805671163544213162691376140891336983999792473021836936480303965728214691821811609722301340928487720622707534467059509275713898708044257 : Int) * 9584415173361326475944257053046310053930979484482455544719798757482117836607007945196954761604557140062777153307936207322952214872106449899453420707182104794890240 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) / q11EdgeS000G004082F03LogDown)) + ((q11EdgeS000G004082F03LogK : Rat) * L2.hi)) = N3.frac (649346558522501123204748732897301904106299805671163544213162691376140891336983999792473021836936480303965728214691821811609722301340928487720622707534467059509275713898708044257) (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905536215415 : Int) * 182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 ≤ (649346558522348609952770474745780866553057790237329228185043714165894140441184620995185997482512322385882964610831704218061463335455111923636411516268950219770478772074063754783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143289404564220894979311415797164684990359591680956996969152516551013129487039144051113740075470421612698380777521881180608481365757531532232283231074437202007530652658835652608 rfl
  have hInt114 : (649346558522348609952770474745780866553057790237329228185043714165894140441184620995185997482512322385882964610831704218061463335455111923636411516268950219770478772074063754783 : Int) * 1099511627776 < ((3905536215415 : Int)+1) * 182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39518807207960167260225957803724712705772676928708979454488664583823407618654824630163625830378217685984349960315647187825513211118278135344571869694264442792469347341164347391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogK : Rat) * L2.lo))) = N3.frac (3905536215415) 1099511627776 := root129_rdn_cert (3905536215415 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905536215417 : Int)-1) * 182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 < (649346558522501123204748732897301904106299805671163544213162691376140891336983999792473021836936480303965728214691821811609722301340928487720622707534467059509275713898708044257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128171286732065705079810892669827943024310964235994640380163799471737734516022455986097793818880457482861582328706524004075110916056187513959922009449683722752948924399518482431 rfl
  have hInt118 : (649346558522501123204748732897301904106299805671163544213162691376140891336983999792473021836936480303965728214691821811609722301340928487720622707534467059509275713898708044257 : Int) * 1099511627776 ≤ (3905536215417 : Int) * 182808211772181062239537373600889397696132268609665976423641181134836537105693968681277365905848639298682730737837528368433994576875809667576855100768701644800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54636925040115357159726480931061454671821304373671336043477381663098802589671512695179572086968181815821148409131004364358883660819622153616933091319017922047051075600481517568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) / q11EdgeS000G004082F03LogDown)) + ((q11EdgeS000G004082F03LogK : Rat) * L2.hi))) = N3.frac (3905536215417) 1099511627776 := root129_rup_cert (3905536215417 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082F03LogPositive.lo = N3.frac (3905536215415) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G004082F03LogPositive.hi = N3.frac (3905536215417) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905536215415 : Int) * 1099511627776 = (3905536215415 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogK : Rat) * L2.lo))) = q11EdgeS000G004082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905536215417 : Int) * 1099511627776 = (3905536215417 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082F03LogY * q11EdgeS000G004082F03LogP6) / ((1 : Rat) - (q11EdgeS000G004082F03LogY ^ 2))))) + ((q11EdgeS000G004082F03LogUp - q11EdgeS000G004082F03LogDown) / q11EdgeS000G004082F03LogDown)) + ((q11EdgeS000G004082F03LogK : Rat) * L2.hi))) = q11EdgeS000G004082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082F03LogValue : QI := ⟨((3905536215415 : Rat) / 1099511627776), ((3905536215417 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F03LogValue_exact : logI q11EdgeS000G004082F03LogArgument = q11EdgeS000G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082F03LogArgument q11EdgeS000G004082F03LogK q11EdgeS000G004082F03LogPositive q11EdgeS000G004082F03LogValue q11EdgeS000G004082F03LogK_exact q11EdgeS000G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03LogArgument = N3.frac (87215237055569978826451940006324516737881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (87215237055569978826451940006324516737881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87215237055569978826451940006324516737880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F03LogPositive.lo = N3.frac (3905536215415) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082F03LogPositive.hi = N3.frac (3905536215417) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082F03LogValue.lo = N3.frac (3905536215415) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082F03LogValue.hi = N3.frac (3905536215417) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905536215415 : Int) * 1099511627776 = (3905536215415 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082F03LogPositive.lo = q11EdgeS000G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905536215417 : Int) * 1099511627776 = (3905536215417 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082F03LogPositive.hi = q11EdgeS000G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082F03AtanMagnitude : Rat := ((98440665082979333047 : Rat) / 131731105000000000)
def q11EdgeS000G004082F03AtanReduced : Rat := ((131731105000000000 : Rat) / 98440665082979333047)
def q11EdgeS000G004082F03AtanRatio : Rat := ((131731105000000000 : Rat) / 98440665082979333047)
def q11EdgeS000G004082F03AtanDown : Rat := ((1471341965 : Rat) / 1099511627776)
def q11EdgeS000G004082F03AtanUp : Rat := ((735670983 : Rat) / 549755813888)
def q11EdgeS000G004082F03AtanIndex : Nat := 0
theorem q11EdgeS000G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082F03AtanArgument = q11EdgeS000G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082F03AtanArgument = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (0 : Int) * 131731105000000000 ≤ (98440665082979333047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98440665082979333047 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082F03AtanMagnitude = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98440665082979333047 : Int) * 131731105000000000 = (98440665082979333047 : Int) * 131731105000000000 := rfl
  have hBridge11 : q11EdgeS000G004082F03AtanArgument = q11EdgeS000G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082F03AtanMagnitude = q11EdgeS000G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G004082F03AtanMagnitude = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt5 : (1 : Int) * 131731105000000000 < (98440665082979333047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98308933977979333046 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131731105000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131731105000000000 * (98440665082979333047 : Int) = (131731105000000000 : Int) * 1 * (98440665082979333047 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082F03AtanMagnitude) = N3.frac (131731105000000000) (98440665082979333047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082F03AtanReduced = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hInt14 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131731105000000000 : Int) * 98440665082979333047 = (131731105000000000 : Int) * 98440665082979333047 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082F03AtanMagnitude) = q11EdgeS000G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082F03AtanIndex_exact : atIdx q11EdgeS000G004082F03AtanReduced = q11EdgeS000G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G004082F03AtanReduced = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (98440665082979333047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98440665082979333046 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131731105000000000 : Int) * 8 < (1 : Int) * 98440665082979333047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97386816242979333046 rfl
  have hBridge13 : q11EdgeS000G004082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082F03AtanIndex]
theorem q11EdgeS000G004082F03AtanRatio_exact : (q11EdgeS000G004082F03AtanReduced - (q11EdgeS000G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082F03AtanReduced * ((q11EdgeS000G004082F03AtanIndex : Rat) / 4)) = q11EdgeS000G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G004082F03AtanReduced = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131731105000000000 : Int) * 1 - (0 : Int) * 98440665082979333047) * (98440665082979333047 : Int) = (131731105000000000 : Int) * 98440665082979333047 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082F03AtanReduced - ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (131731105000000000) (98440665082979333047) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131731105000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 98440665082979333047 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082F03AtanReduced * ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082F03AtanReduced * ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131731105000000000 : Int) * 1 * (98440665082979333047 : Int) = (131731105000000000 : Int) * 98440665082979333047 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F03AtanReduced - ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F03AtanReduced * ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131731105000000000) (98440665082979333047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082F03AtanRatio = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hInt35 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (98440665082979333047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131731105000000000 : Int) * 98440665082979333047 = (131731105000000000 : Int) * 98440665082979333047 := rfl
  have hBridge38 : ((q11EdgeS000G004082F03AtanReduced - ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F03AtanReduced * ((q11EdgeS000G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082F03AtanDown_exact : rdn q11EdgeS000G004082F03AtanRatio = q11EdgeS000G004082F03AtanDown := by
  have hBridge1 : q11EdgeS000G004082F03AtanRatio = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hInt2 : 0 < (98440665082979333047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1471341965 : Int) * 98440665082979333047 ≤ (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88183472540237582645 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 < ((1471341965 : Int)+1) * 98440665082979333047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10257192542741750401 rfl
  have hBridge5 : (rdn q11EdgeS000G004082F03AtanRatio) = N3.frac (1471341965) 1099511627776 := root129_rdn_cert (1471341965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1471341965 : Int) * 1099511627776 = (1471341965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082F03AtanRatio) = q11EdgeS000G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082F03AtanUp_exact : rup q11EdgeS000G004082F03AtanRatio = q11EdgeS000G004082F03AtanUp := by
  have hBridge1 : q11EdgeS000G004082F03AtanRatio = N3.frac (131731105000000000) (98440665082979333047) := rfl
  have hInt2 : 0 < (98440665082979333047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1471341966 : Int)-1) * 98440665082979333047 < (131731105000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88183472540237582644 rfl
  have hInt4 : (131731105000000000 : Int) * 1099511627776 ≤ (1471341966 : Int) * 98440665082979333047 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10257192542741750402 rfl
  have hBridge5 : (rup q11EdgeS000G004082F03AtanRatio) = N3.frac (1471341966) 1099511627776 := root129_rup_cert (1471341966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F03AtanUp = N3.frac (735670983) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1471341966 : Int) * 549755813888 = (735670983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082F03AtanRatio) = q11EdgeS000G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082F03AtanH0 : Rat := ((1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G004082F03AtanH1 : Rat := ((493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G004082F03AtanH2 : Rat := ((1224423449749392523205561441356401503255677598450188769332446314648543660893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082F03AtanH3 : Rat := ((144688460576301671864073702430973576514006844122799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082F03AtanH4 : Rat := ((13298164532136319191216911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F03AtanP1 : Rat := ((2164847177970061225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082F03AtanP2 : Rat := ((4686563303964937938857842430248500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082F03AtanP3 : Rat := ((10145693342966542143600873843451699715257823195700765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082F03AtanP4 : Rat := ((21963875602070755277778349360565141656076816426493076160074790060625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082F03AtanP5 : Rat := ((47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082F03AtanP6 : Rat := ((102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082F03AtanH6_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 6 0 = q11EdgeS000G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082F03AtanH5_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 5 1 = q11EdgeS000G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2164847177970061225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH6)) = q11EdgeS000G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 5 0 q11EdgeS000G004082F03AtanH6 q11EdgeS000G004082F03AtanH5 q11EdgeS000G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9320c6d1c31604c9 : q11EdgeS000G004082F03AtanH4 = N3.frac (13298164532136319191216911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanH4_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 4 2 = q11EdgeS000G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH4 = N3.frac (13298164532136319191216911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9320c6d1c31604c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2164847177970061225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2164847177970061225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH5) = N3.frac (-2164847177970061225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2164847177970061225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298164532136319191216911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH5)) = N3.frac (13298164532136319191216911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298164532136319191216911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298164532136319191216911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH5)) = q11EdgeS000G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 4 1 q11EdgeS000G004082F03AtanH5 q11EdgeS000G004082F03AtanH4 q11EdgeS000G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7decbf4d8d95df6c : q11EdgeS000G004082F03AtanH3 = N3.frac (144688460576301671864073702430973576514006844122799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanH3_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 3 3 = q11EdgeS000G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH3 = N3.frac (144688460576301671864073702430973576514006844122799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7decbf4d8d95df6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH4 = N3.frac (13298164532136319191216911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9320c6d1c31604c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2164847177970061225 : Int) * (13298164532136319191216911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28788493959576870156572562634633132925375975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH4) = N3.frac (-28788493959576870156572562634633132925375975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28788493959576870156572562634633132925375975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688460576301671864073702430973576514006844122799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH4)) = N3.frac (144688460576301671864073702430973576514006844122799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688460576301671864073702430973576514006844122799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688460576301671864073702430973576514006844122799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH4)) = q11EdgeS000G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 3 2 q11EdgeS000G004082F03AtanH4 q11EdgeS000G004082F03AtanH3 q11EdgeS000G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_608fea6d613cb27f : q11EdgeS000G004082F03AtanH2 = N3.frac (1224423449749392523205561441356401503255677598450188769332446314648543660893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanH2_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 2 4 = q11EdgeS000G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH2 = N3.frac (1224423449749392523205561441356401503255677598450188769332446314648543660893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_608fea6d613cb27f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH3 = N3.frac (144688460576301671864073702430973576514006844122799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7decbf4d8d95df6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2164847177970061225 : Int) * (144688460576301671864073702430973576514006844122799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-313228405563439132745331688205642553748416923033729165356569448368775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH3) = N3.frac (-313228405563439132745331688205642553748416923033729165356569448368775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-313228405563439132745331688205642553748416923033729165356569448368775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423449749392523205561441356401503255677598450188769332446314648543660893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH3)) = N3.frac (1224423449749392523205561441356401503255677598450188769332446314648543660893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423449749392523205561441356401503255677598450188769332446314648543660893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423449749392523205561441356401503255677598450188769332446314648543660893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH3)) = q11EdgeS000G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 2 3 q11EdgeS000G004082F03AtanH3 q11EdgeS000G004082F03AtanH2 q11EdgeS000G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_db00ddd1361ab8d4 : q11EdgeS000G004082F03AtanH1 = N3.frac (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanH1_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 1 5 = q11EdgeS000G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH1 = N3.frac (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db00ddd1361ab8d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH2 = N3.frac (1224423449749392523205561441356401503255677598450188769332446314648543660893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_608fea6d613cb27f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2164847177970061225 : Int) * (1224423449749392523205561441356401503255677598450188769332446314648543660893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-530137929966067894581817666217416940763313292413414966352819759566165759136031611442569634785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH2) = N3.frac (-530137929966067894581817666217416940763313292413414966352819759566165759136031611442569634785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-530137929966067894581817666217416940763313292413414966352819759566165759136031611442569634785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH2)) = N3.frac (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH2)) = q11EdgeS000G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 1 4 q11EdgeS000G004082F03AtanH2 q11EdgeS000G004082F03AtanH1 q11EdgeS000G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52a8f420cfdfee4d : q11EdgeS000G004082F03AtanH0 = N3.frac (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanH0_exact : hsum (-q11EdgeS000G004082F03AtanDown ^ 2) 0 6 = q11EdgeS000G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge8 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (-2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F03AtanH0 = N3.frac (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52a8f420cfdfee4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F03AtanH1 = N3.frac (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db00ddd1361ab8d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2164847177970061225 : Int) * (493412475159800262965355432307500321056283981351094376442800258587173190489568831023692799512714271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1068162604424916533248205270280001489189908373269989439600091207680025851116816326242300867084987906300945975801241975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH1) = N3.frac (-1068162604424916533248205270280001489189908373269989439600091207680025851116816326242300867084987906300945975801241975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1068162604424916533248205270280001489189908373269989439600091207680025851116816326242300867084987906300945975801241975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH1)) = N3.frac (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F03AtanDown ^ 2)) * q11EdgeS000G004082F03AtanH1)) = q11EdgeS000G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F03AtanDown ^ 2) 0 5 q11EdgeS000G004082F03AtanH1 q11EdgeS000G004082F03AtanH0 q11EdgeS000G004082F03AtanH1_exact hBridge33
theorem q11EdgeS000G004082F03AtanP0_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8dced991286b2cea : q11EdgeS000G004082F03AtanP1 = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP1_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP1 = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dced991286b2cea
  have hBridge2 : q11EdgeS000G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP0 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2164847177970061225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2164847177970061225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP0 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 0 q11EdgeS000G004082F03AtanP0 q11EdgeS000G004082F03AtanP1 q11EdgeS000G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f99f56de04e3098 : q11EdgeS000G004082F03AtanP2 = N3.frac (4686563303964937938857842430248500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP2_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP2 = N3.frac (4686563303964937938857842430248500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f99f56de04e3098
  have hBridge2 : q11EdgeS000G004082F03AtanP1 = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dced991286b2cea
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2164847177970061225 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4686563303964937938857842430248500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP1 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (4686563303964937938857842430248500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4686563303964937938857842430248500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4686563303964937938857842430248500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP1 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 1 q11EdgeS000G004082F03AtanP1 q11EdgeS000G004082F03AtanP2 q11EdgeS000G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0c413b5ffba0954 : q11EdgeS000G004082F03AtanP3 = N3.frac (10145693342966542143600873843451699715257823195700765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP3_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP3 = N3.frac (10145693342966542143600873843451699715257823195700765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0c413b5ffba0954
  have hBridge2 : q11EdgeS000G004082F03AtanP2 = N3.frac (4686563303964937938857842430248500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f99f56de04e3098
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4686563303964937938857842430248500625 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10145693342966542143600873843451699715257823195700765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP2 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (10145693342966542143600873843451699715257823195700765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10145693342966542143600873843451699715257823195700765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10145693342966542143600873843451699715257823195700765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP2 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 2 q11EdgeS000G004082F03AtanP2 q11EdgeS000G004082F03AtanP3 q11EdgeS000G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6151e8f2066abe89 : q11EdgeS000G004082F03AtanP4 = N3.frac (21963875602070755277778349360565141656076816426493076160074790060625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP4_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP4 = N3.frac (21963875602070755277778349360565141656076816426493076160074790060625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6151e8f2066abe89
  have hBridge2 : q11EdgeS000G004082F03AtanP3 = N3.frac (10145693342966542143600873843451699715257823195700765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0c413b5ffba0954
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10145693342966542143600873843451699715257823195700765625 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21963875602070755277778349360565141656076816426493076160074790060625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP3 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (21963875602070755277778349360565141656076816426493076160074790060625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21963875602070755277778349360565141656076816426493076160074790060625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21963875602070755277778349360565141656076816426493076160074790060625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP3 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 3 q11EdgeS000G004082F03AtanP3 q11EdgeS000G004082F03AtanP4 q11EdgeS000G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5992a6fac2e8f39 : q11EdgeS000G004082F03AtanP5 = N3.frac (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP5_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP5 = N3.frac (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5992a6fac2e8f39
  have hBridge2 : q11EdgeS000G004082F03AtanP4 = N3.frac (21963875602070755277778349360565141656076816426493076160074790060625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6151e8f2066abe89
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21963875602070755277778349360565141656076816426493076160074790060625390625 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP4 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP4 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 4 q11EdgeS000G004082F03AtanP4 q11EdgeS000G004082F03AtanP5 q11EdgeS000G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5faa05908bf79708 : q11EdgeS000G004082F03AtanP6 = N3.frac (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanP6_exact : (q11EdgeS000G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G004082F03AtanP6 = N3.frac (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5faa05908bf79708
  have hBridge2 : q11EdgeS000G004082F03AtanP5 = N3.frac (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5992a6fac2e8f39
  have hBridge3 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1471341965 : Int) * (1471341965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2164847177970061225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F03AtanDown ^ 2) = (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanDown) := pow_two q11EdgeS000G004082F03AtanDown
  have hBridge10 : (q11EdgeS000G004082F03AtanDown ^ 2) = N3.frac (2164847177970061225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47548434114428353989648679846376082897950788943233169171967905285472982686881606320791015625 : Int) * (2164847177970061225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F03AtanP5 * (q11EdgeS000G004082F03AtanDown ^ 2)) = N3.frac (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F03AtanP5 * (q11EdgeS000G004082F03AtanDown ^ 2)) = q11EdgeS000G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F03AtanDown ^ 2) 5 q11EdgeS000G004082F03AtanP5 q11EdgeS000G004082F03AtanP6 q11EdgeS000G004082F03AtanP5_exact hBridge19
def q11EdgeS000G004082F03AtanSeries : QI := ⟨((41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Rat) / (9009 * 2 ^ 520)), ((41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G004082F03AtanShifted : QI := ⟨((41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Rat) / (9009 * 2 ^ 520)), ((41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G004082F03AtanPositive : QI := ⟨((4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082F03AtanValue : QI := ⟨((1725637485091 : Rat) / 1099511627776), ((1725637485093 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09f76a0a39fe692e : q11EdgeS000G004082F03AtanSeries.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6ec57439e7b1492 : q11EdgeS000G004082F03AtanSeries.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanSeries_exact : atser q11EdgeS000G004082F03AtanRatio = q11EdgeS000G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082F03AtanRatio q11EdgeS000G004082F03AtanDown q11EdgeS000G004082F03AtanUp q11EdgeS000G004082F03AtanH0 q11EdgeS000G004082F03AtanP6 q11EdgeS000G004082F03AtanSeries
    q11EdgeS000G004082F03AtanDown_exact q11EdgeS000G004082F03AtanUp_exact q11EdgeS000G004082F03AtanH0_exact q11EdgeS000G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03AtanDown = N3.frac (1471341965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082F03AtanUp = N3.frac (735670983) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082F03AtanH0 = N3.frac (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52a8f420cfdfee4d
  have hBridge7 : q11EdgeS000G004082F03AtanP6 = N3.frac (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5faa05908bf79708
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1471341965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471341965 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1471341965 : Int) * (1789498097351623227715018737992816948908996924522278624402207333991461122031819831062017987522268432197174597231138211667593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (2632963646921098615805858129970171445493068141105566117505440689132407700511402582760757582626359916286460139338146455541582211440245 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) = N3.frac (2632963646921098615805858129970171445493068141105566117505440689132407700511402582760757582626359916286460139338146455541582211440245) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1471341965 : Int) * (102935093409515609347121791033136292433355139315368831846687370839450987541375416666429949040258416211181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) = N3.frac (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat)) = N3.frac (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((2632963646921098615805858129970171445493068141105566117505440689132407700511402582760757582626359916286460139338146455541582211440245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) - ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat))) = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((2632963646921098615805858129970171445493068141105566117505440689132407700511402582760757582626359916286460139338146455541582211440245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (151452722604615246354966543113014132621707382223123531749059574951601515530317824360678790755743682215947850089111328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (41379750553304959195807440884570845206728207444644350521639962648003521559236258875169829878800372705467775880147059244043491513737822418634240539651684281185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) + ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat))) = N3.frac (41379750553304959195807440884570845206728207444644350521639962648003521559236258875169829878800372705467775880147059244043491513737822418634240539651684281185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((735670983 : Int) * 1099511627776 - (1471341965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082F03AtanUp - q11EdgeS000G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((41379750553304959195807440884570845206728207444644350521639962648003521559236258875169829878800372705467775880147059244043491513737822418634240539651684281185 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) + ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F03AtanUp - q11EdgeS000G004082F03AtanDown)) = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082F03AtanSeries.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f76a0a39fe692e
  have hBridge52 : q11EdgeS000G004082F03AtanSeries.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ec57439e7b1492
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) - ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat))) = q11EdgeS000G004082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanH0) + ((q11EdgeS000G004082F03AtanDown * q11EdgeS000G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F03AtanUp - q11EdgeS000G004082F03AtanDown)) = q11EdgeS000G004082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33fb592ab634caac : q11EdgeS000G004082F03AtanShifted.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f6f98e168aa636b : q11EdgeS000G004082F03AtanShifted.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanShifted_exact : atanS q11EdgeS000G004082F03AtanReduced = q11EdgeS000G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082F03AtanReduced q11EdgeS000G004082F03AtanRatio q11EdgeS000G004082F03AtanIndex q11EdgeS000G004082F03AtanSeries q11EdgeS000G004082F03AtanShifted
    q11EdgeS000G004082F03AtanIndex_exact q11EdgeS000G004082F03AtanRatio_exact q11EdgeS000G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03AtanSeries.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f76a0a39fe692e
  have hBridge5 : q11EdgeS000G004082F03AtanSeries.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ec57439e7b1492
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082F03AtanSeries.lo) = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082F03AtanSeries.hi) = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082F03AtanShifted.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fb592ab634caac
  have hBridge17 : q11EdgeS000G004082F03AtanShifted.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f6f98e168aa636b
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082F03AtanSeries.lo) = q11EdgeS000G004082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082F03AtanSeries.hi) = q11EdgeS000G004082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c491bbf85f2ed331 : q11EdgeS000G004082F03AtanPositive.lo = N3.frac (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38c5e5af15127853 : q11EdgeS000G004082F03AtanPositive.hi = N3.frac (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F03AtanPositive_exact : atanP q11EdgeS000G004082F03AtanMagnitude = q11EdgeS000G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082F03AtanMagnitude q11EdgeS000G004082F03AtanReduced q11EdgeS000G004082F03AtanShifted q11EdgeS000G004082F03AtanPositive
    q11EdgeS000G004082F03AtanReduced_exact q11EdgeS000G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03AtanMagnitude = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (1 : Int) * 131731105000000000 < (98440665082979333047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98308933977979333046 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082F03AtanShifted.lo = N3.frac (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fb592ab634caac
  have hBridge24 : q11EdgeS000G004082F03AtanShifted.hi = N3.frac (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f6f98e168aa636b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (41379750581428791885604214897087654649934842693133471188908687746093666608501232870197098350464210387966775048325940066516243779402913231528948701976052476769 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F03AtanShifted.hi) = N3.frac (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (41379750553304959195807440884570844996814733914647619073656333893365933745549827113920614874603801822548075355126554680142687526277078867330520316143383499935 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F03AtanShifted.lo) = N3.frac (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082F03AtanPositive.lo = N3.frac (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c491bbf85f2ed331
  have hBridge46 : q11EdgeS000G004082F03AtanPositive.hi = N3.frac (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c5e5af15127853
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F03AtanShifted.hi) = q11EdgeS000G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F03AtanShifted.lo) = q11EdgeS000G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082F03AtanValue_exact : atanI q11EdgeS000G004082F03AtanArgument = q11EdgeS000G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082F03AtanArgument q11EdgeS000G004082F03AtanMagnitude q11EdgeS000G004082F03AtanPositive q11EdgeS000G004082F03AtanValue
    q11EdgeS000G004082F03AtanMagnitude_exact q11EdgeS000G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03AtanArgument = N3.frac (98440665082979333047) (131731105000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131731105000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131731104999999999 rfl
  have hInt7 : (0 : Int) * 131731105000000000 ≤ (98440665082979333047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98440665082979333047 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F03AtanPositive.lo = N3.frac (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c491bbf85f2ed331
  have hBridge10 : q11EdgeS000G004082F03AtanPositive.hi = N3.frac (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c5e5af15127853
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725637485091 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 209738578703929681348961789502448852816321093824372190743072150324091487989114054434019591461603590624648048065134675325316560307524562839495017809543051200112748749737951232 rfl
  have hInt13 : (4628328315157218863086802185913857312211660293761237542489869098110202669479775830011486633499169344764425325770065657861908414447823063861433939066936515318262928618060061807 : Int) * 1099511627776 < ((1725637485091 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2739259019949704529345920808369535223415651725455824878102425043193715449191857252060318434714803464552585765665384192646887266114663587762248652695725787199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082F03AtanPositive.lo) = N3.frac (1725637485091) 1099511627776 := root129_rdn_cert (1725637485091 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725637485093 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 209738594916215431364824296609528461132510587927300876758145257298380656501497647365835631956139396841019200250274613079836120978702844105618276168854136505878453218101428223 rfl
  have hInt17 : (4628328315159900960793063742473687831597837353843272276343323994121574790236500970489218612852495581203114466967269961183827828245815814218998818328006412692139757627324687249 : Int) * 1099511627776 ≤ (1725637485093 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2739259003737418779330058301262455615099462231352896192087351936219426280679473659128502394220267658336214613480244254892367705443485306496125394336414701894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082F03AtanPositive.hi) = N3.frac (1725637485093) 1099511627776 := root129_rup_cert (1725637485093 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082F03AtanValue.lo = N3.frac (1725637485091) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G004082F03AtanValue.hi = N3.frac (1725637485093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725637485091 : Int) * 1099511627776 = (1725637485091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082F03AtanPositive.lo) = q11EdgeS000G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725637485093 : Int) * 1099511627776 = (1725637485093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082F03AtanPositive.hi) = q11EdgeS000G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082F03 : EV := ⟨⟨((5053287132197 : Rat) / 1099511627776), ((5053287132203 : Rat) / 1099511627776)⟩, ⟨((3905536215415 : Rat) / 2199023255552), ((3905536215417 : Rat) / 2199023255552)⟩, ⟨((1725637485091 : Rat) / 1099511627776), ((1725637485093 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G004082F03AtU_exact : edge q11EdgeS000G004082F03U q11EdgeS000G004082Y = q11EdgeS000G004082F03 := by
  refine q11Edge082_exact q11EdgeS000G004082F03U q11EdgeS000G004082Y q11EdgeS000G004082F03LogArgument q11EdgeS000G004082F03AtanArgument q11EdgeS000G004082F03LogValue q11EdgeS000G004082F03AtanValue q11EdgeS000G004082F03
    q11EdgeS000G004082F03LogArgument_exact q11EdgeS000G004082F03AtanArgument_exact q11EdgeS000G004082F03LogValue_exact q11EdgeS000G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F03U = N3.frac (295321995248937999141) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (295321995248937999141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295321995248937999141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082F03LogValue.lo = N3.frac (3905536215415) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082F03LogValue.hi = N3.frac (3905536215417) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905536215415 : Int) * (2199023255552 : Int) = (3905536215415 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) = N3.frac (3905536215415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905536215417 : Int) * (2199023255552 : Int) = (3905536215417 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) = N3.frac (3905536215417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082F03AtanValue.lo = N3.frac (1725637485091) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G004082F03AtanValue.hi = N3.frac (1725637485093) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905536215415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706512959863 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706512959863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (295321995248937999141 : Int) * (1706512959863 : Int) * (109952472586787197904842915840000 : Int) = (503970812224912008421480861477683 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (503970812224912008421480861477683) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (1725637485091 : Int) * (171800738416854996726317056 : Int) = (2131126244441798020828125 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.lo) = N3.frac (2131126244441798020828125) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((503970812224912008421480861477683 : Int) * 171800738416854996726317056 + (2131126244441798020828125 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (505334733021354759154810861477683 : Int) * 109952472586787197904842915840000 * 171800738416854996726317056 := rfl
  have hBridge57 : ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.lo)) = N3.frac (505334733021354759154810861477683) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905536215417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706512959865 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706512959865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (295321995248937999141 : Int) * (1706512959865 : Int) * (21990494517357439580968583168000 : Int) = (100794162445100530482395747495193 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (100794162445100530482395747495193) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (1725637485093 : Int) * (171800738416854996726317056 : Int) = (2131126244444267979046875 : Int) * 10000119126451609 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.hi) = N3.frac (2131126244444267979046875) (171800738416854996726317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171800738416854996726317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21990494517357439580968583168000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((100794162445100530482395747495193 : Int) * 171800738416854996726317056 + (2131126244444267979046875 : Int) * 21990494517357439580968583168000) * (21990494517357439580968583168000 : Int) = (101066946604389396783713747495193 : Int) * 21990494517357439580968583168000 * 171800738416854996726317056 := rfl
  have hBridge77 : ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.hi)) = N3.frac (101066946604389396783713747495193) (21990494517357439580968583168000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5053287132197 : Int) * 109952472586787197904842915840000 ≤ (505334733021354759154810861477683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5012312593383201847062726443008 rfl
  have hInt80 : (505334733021354759154810861477683 : Int) * 1099511627776 < ((5053287132197 : Int)+1) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104940159993403996057780189396991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.lo))) = N3.frac (5053287132197) 1099511627776 := root129_rdn_cert (5053287132197 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21990494517357439580968583168000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5053287132203 : Int)-1) * 21990494517357439580968583168000 < (101066946604389396783713747495193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21281592733625300386850189344767 rfl
  have hInt84 : (101066946604389396783713747495193 : Int) * 1099511627776 ≤ (5053287132203 : Int) * 21990494517357439580968583168000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708901783732139194118393823232 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.hi))) = N3.frac (5053287132203) 1099511627776 := root129_rup_cert (5053287132203 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082F03.g.lo = N3.frac (5053287132197) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5053287132197 : Int) * 1099511627776 = (5053287132197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.lo))) = q11EdgeS000G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082F03.g.hi = N3.frac (5053287132203) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5053287132203 : Int) * 1099511627776 = (5053287132203 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F03AtanValue.hi))) = q11EdgeS000G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082F03.l.lo = N3.frac (3905536215415) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905536215415 : Int) * 2199023255552 = (3905536215415 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.lo) = q11EdgeS000G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082F03.l.hi = N3.frac (3905536215417) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905536215417 : Int) * 2199023255552 = (3905536215417 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F03LogValue.hi) = q11EdgeS000G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082F03.a.lo = N3.frac (1725637485091) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725637485091 : Int) * 1099511627776 = (1725637485091 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G004082F03AtanValue.lo = q11EdgeS000G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082F03.a.hi = N3.frac (1725637485093) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725637485093 : Int) * 1099511627776 = (1725637485093 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G004082F03AtanValue.hi = q11EdgeS000G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082F03_exact : edge (q11EdgeS000G004082X + frequencyEdge 3) q11EdgeS000G004082Y = q11EdgeS000G004082F03 := by
  rw [q11EdgeS000G004082F03U_exact]
  exact q11EdgeS000G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
