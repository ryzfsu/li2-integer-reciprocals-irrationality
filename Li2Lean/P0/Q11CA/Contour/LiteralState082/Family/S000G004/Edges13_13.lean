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
def q11EdgeS000G004082F04U : Rat := ((345322590881196044141 : Rat) / 50000595632258045000)
def q11EdgeS000G004082F04LogArgument : Rat := ((119247847950658121986780358589747220427881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082F04AtanArgument : Rat := ((345322590881196044141 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082F04U_exact : q11EdgeS000G004082X + frequencyEdge 4 = q11EdgeS000G004082F04U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 2 + (9 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (345322590881196044141 : Int) * 50000595632258045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G004082X + frequencyEdge 4) = N3.frac (345322590881196044141) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082F04U = N3.frac (345322590881196044141) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (345322590881196044141 : Int) * 50000595632258045000 = (345322590881196044141 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X + frequencyEdge 4) = q11EdgeS000G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082F04LogArgument_exact : q11EdgeS000G004082F04U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082F04LogArgument := by
  have hBridge1 : q11EdgeS000G004082F04U = N3.frac (345322590881196044141) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (345322590881196044141 : Int) * (345322590881196044141 : Int) * (2500059563580582286823785467222025000000 : Int) = (119247691772901901297555358589747220427881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082F04U * q11EdgeS000G004082F04U) = N3.frac (119247691772901901297555358589747220427881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04U ^ 2) = (q11EdgeS000G004082F04U * q11EdgeS000G004082F04U) := pow_two q11EdgeS000G004082F04U
  have hBridge8 : (q11EdgeS000G004082F04U ^ 2) = N3.frac (119247691772901901297555358589747220427881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((119247691772901901297555358589747220427881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082F04U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082F04LogArgument = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 = (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082F04U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082F04AtanArgument_exact : q11EdgeS000G004082F04U / q11EdgeS000G004082Y = q11EdgeS000G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G004082F04U = N3.frac (345322590881196044141) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (345322590881196044141 : Int) * 10000119126451609 * (395193315000000000 : Int) = (345322590881196044141 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082F04U / q11EdgeS000G004082Y) = N3.frac (345322590881196044141) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082F04AtanArgument = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345322590881196044141 : Int) * 395193315000000000 = (345322590881196044141 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082F04U / q11EdgeS000G004082Y) = q11EdgeS000G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082F04LogK : Int := 6
def q11EdgeS000G004082F04LogDown : Rat := ((51215340479 : Rat) / 68719476736)
def q11EdgeS000G004082F04LogUp : Rat := ((819445447665 : Rat) / 1099511627776)
def q11EdgeS000G004082F04LogY : Rat := ((-17504136257 : Rat) / 119934817215)
theorem q11EdgeS000G004082F04LogK_exact : logRed q11EdgeS000G004082F04LogArgument = q11EdgeS000G004082F04LogK := by
  have hBridge1 : q11EdgeS000G004082F04LogArgument = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (950881586864184989795609310401706554521 : Int) * 119247847950658121986780358589747220427881 + (-45355152549670852324580992653755505350955 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082F04LogArgument.num = (119247847950658121986780358589747220427881 : Int) ∧ q11EdgeS000G004082F04LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (950881586864184989795609310401706554521) (-45355152549670852324580992653755505350955) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 119247847950658121986780358589747220427881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (119247847950658121986780358589747220427881 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 119247847950658121986780358589747220427881 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (119247847950658121986780358589747220427881 : Int) * 1 * (160003812069157266356722269902209600000000 : Int) = (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082F04LogArgument / pow2z (6 : Int)) = N3.frac (119247847950658121986780358589747220427881) (160003812069157266356722269902209600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (119247847950658121986780358589747220427881 : Int) * 3 ≤ (4 : Int) * 160003812069157266356722269902209600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282271704424654699466548003839596738716357 rfl
  have hBridge42 : (q11EdgeS000G004082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160003812069157266356722269902209600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160003812069157266356722269902209599999999 rfl
  have hInt45 : (2 : Int) * 160003812069157266356722269902209600000000 ≤ (119247847950658121986780358589747220427881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37735919713659833246896535964822461283643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 119247847950658121986780358589747220427881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G004082F04LogDown_exact : rdn (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK) = q11EdgeS000G004082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogArgument = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160003812069157266356722269902209600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119247847950658121986780358589747220427881 : Int) * 1 * (160003812069157266356722269902209600000000 : Int) = (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK) = N3.frac (119247847950658121986780358589747220427881) (160003812069157266356722269902209600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160003812069157266356722269902209600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819445447664 : Int) * 160003812069157266356722269902209600000000 ≤ (119247847950658121986780358589747220427881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55955179257280450663570942272543124422656 rfl
  have hInt18 : (119247847950658121986780358589747220427881 : Int) * 1099511627776 < ((819445447664 : Int)+1) * 160003812069157266356722269902209600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104048632811876815693151327629666475577343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK)) = N3.frac (819445447664) 1099511627776 := root129_rdn_cert (819445447664 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F04LogDown = N3.frac (51215340479) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819445447664 : Int) * 68719476736 = (51215340479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK)) = q11EdgeS000G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F04LogUp_exact : rup (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK) = q11EdgeS000G004082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogArgument = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160003812069157266356722269902209600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119247847950658121986780358589747220427881 : Int) * 1 * (160003812069157266356722269902209600000000 : Int) = (119247847950658121986780358589747220427881 : Int) * 2500059563580582286823785467222025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK) = N3.frac (119247847950658121986780358589747220427881) (160003812069157266356722269902209600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160003812069157266356722269902209600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819445447665 : Int)-1) * 160003812069157266356722269902209600000000 < (119247847950658121986780358589747220427881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55955179257280450663570942272543124422655 rfl
  have hInt18 : (119247847950658121986780358589747220427881 : Int) * 1099511627776 ≤ (819445447665 : Int) * 160003812069157266356722269902209600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104048632811876815693151327629666475577344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK)) = N3.frac (819445447665) 1099511627776 := root129_rup_cert (819445447665 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082F04LogUp = N3.frac (819445447665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819445447665 : Int) * 1099511627776 = (819445447665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082F04LogArgument / pow2z q11EdgeS000G004082F04LogK)) = q11EdgeS000G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082F04LogY_exact : logCoordinate q11EdgeS000G004082F04LogDown = q11EdgeS000G004082F04LogY := by
  have hBridge1 : q11EdgeS000G004082F04LogDown = N3.frac (51215340479) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51215340479 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17504136257 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082F04LogDown - (1 : Rat)) = N3.frac (-17504136257) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51215340479 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119934817215 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082F04LogDown + (1 : Rat)) = N3.frac (119934817215) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17504136257 : Int) * 68719476736 * (119934817215 : Int) = (-17504136257 : Int) * 68719476736 * (119934817215 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082F04LogDown - (1 : Rat)) / (q11EdgeS000G004082F04LogDown + (1 : Rat))) = N3.frac (-17504136257) (119934817215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082F04LogDown = ((q11EdgeS000G004082F04LogDown - (1 : Rat)) / (q11EdgeS000G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082F04LogDown = N3.frac (-17504136257) (119934817215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt23 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17504136257 : Int) * 119934817215 = (-17504136257 : Int) * 119934817215 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082F04LogDown = q11EdgeS000G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082F04LogH0 : Rat := ((15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556 : Rat) / 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375)
def q11EdgeS000G004082F04LogH1 : Rat := ((371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269 : Rat) / 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375)
def q11EdgeS000G004082F04LogH2 : Rat := ((15514533246024445585976567306080530311014374894739722017870327178656 : Rat) / 76390813684613437235593792043239320527383336510205412349345724859375)
def q11EdgeS000G004082F04LogH3 : Rat := ((771457347912631283021654441451937392913556669 : Rat) / 5310685471195992912641117568358203833337099375)
def q11EdgeS000G004082F04LogH4 : Rat := ((5962426565158617098108 : Rat) / 52742654728116687972825)
def q11EdgeS000G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F04LogP1 : Rat := ((306394786103621970049 : Rat) / 14384360380395460356225)
def q11EdgeS000G004082F04LogP2 : Rat := ((93877764951484258686861041704835853062401 : Rat) / 206909823553090632960043541624345603896250625)
def q11EdgeS000G004082F04LogP3 : Rat := ((28763657712196118770799193676635139297545239705679481350027649 : Rat) / 2976265468231692359828329560126207293274675448449561520104378890625)
def q11EdgeS000G004082F04LogP4 : Rat := ((8813034752286126278762476076806977448105200640331543400837157401084533129999884801 : Rat) / 42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625)
def q11EdgeS000G004082F04LogP5 : Rat := ((2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249 : Rat) / 615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625)
def q11EdgeS000G004082F04LogP6 : Rat := ((827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201 : Rat) / 8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625)
theorem q11EdgeS000G004082F04LogH6_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 6 0 = q11EdgeS000G004082F04LogH6 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082F04LogH5_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 5 1 = q11EdgeS000G004082F04LogH5 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14384360380395460356225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH6)) = q11EdgeS000G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 5 0 q11EdgeS000G004082F04LogH6 q11EdgeS000G004082F04LogH5 q11EdgeS000G004082F04LogH6_exact hBridge32
theorem q11EdgeS000G004082F04LogH4_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 4 2 = q11EdgeS000G004082F04LogH4 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH4 = N3.frac (5962426565158617098108) (52742654728116687972825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158227964184350063918475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (1 : Int) * (158227964184350063918475 : Int) = (306394786103621970049 : Int) * 14384360380395460356225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH5) = N3.frac (306394786103621970049) (158227964184350063918475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158227964184350063918475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52742654728116687972825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158227964184350063918475 + (306394786103621970049 : Int) * 9) * (52742654728116687972825 : Int) = (5962426565158617098108 : Int) * 9 * 158227964184350063918475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH5)) = N3.frac (5962426565158617098108) (52742654728116687972825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52742654728116687972825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52742654728116687972825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5962426565158617098108 : Int) * 52742654728116687972825 = (5962426565158617098108 : Int) * 52742654728116687972825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH5)) = q11EdgeS000G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 4 1 q11EdgeS000G004082F04LogH5 q11EdgeS000G004082F04LogH4 q11EdgeS000G004082F04LogH5_exact hBridge32
theorem q11EdgeS000G004082F04LogH3_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 3 3 = q11EdgeS000G004082F04LogH3 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH3 = N3.frac (771457347912631283021654441451937392913556669) (5310685471195992912641117568358203833337099375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH4 = N3.frac (5962426565158617098108) (52742654728116687972825) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52742654728116687972825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (758669353027998987520159652622600547619585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (5962426565158617098108 : Int) * (758669353027998987520159652622600547619585625 : Int) = (1826856412090327928784969832762406470567292 : Int) * 14384360380395460356225 * 52742654728116687972825 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH4) = N3.frac (1826856412090327928784969832762406470567292) (758669353027998987520159652622600547619585625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (758669353027998987520159652622600547619585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5310685471195992912641117568358203833337099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 758669353027998987520159652622600547619585625 + (1826856412090327928784969832762406470567292 : Int) * 7) * (5310685471195992912641117568358203833337099375 : Int) = (771457347912631283021654441451937392913556669 : Int) * 7 * 758669353027998987520159652622600547619585625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH4)) = N3.frac (771457347912631283021654441451937392913556669) (5310685471195992912641117568358203833337099375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5310685471195992912641117568358203833337099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5310685471195992912641117568358203833337099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771457347912631283021654441451937392913556669 : Int) * 5310685471195992912641117568358203833337099375 = (771457347912631283021654441451937392913556669 : Int) * 5310685471195992912641117568358203833337099375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH4)) = q11EdgeS000G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 3 2 q11EdgeS000G004082F04LogH4 q11EdgeS000G004082F04LogH3 q11EdgeS000G004082F04LogH4_exact hBridge32
theorem q11EdgeS000G004082F04LogH2_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 2 4 = q11EdgeS000G004082F04LogH2 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH2 = N3.frac (15514533246024445585976567306080530311014374894739722017870327178656) (76390813684613437235593792043239320527383336510205412349345724859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH3 = N3.frac (771457347912631283021654441451937392913556669) (5310685471195992912641117568358203833337099375) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5310685471195992912641117568358203833337099375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (771457347912631283021654441451937392913556669 : Int) * (76390813684613437235593792043239320527383336510205412349345724859375 : Int) = (236370509101758138857808897432666205537707592698639548001182206781 : Int) * 14384360380395460356225 * 5310685471195992912641117568358203833337099375 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH3) = N3.frac (236370509101758138857808897432666205537707592698639548001182206781) (76390813684613437235593792043239320527383336510205412349345724859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76390813684613437235593792043239320527383336510205412349345724859375 + (236370509101758138857808897432666205537707592698639548001182206781 : Int) * 5) * (76390813684613437235593792043239320527383336510205412349345724859375 : Int) = (15514533246024445585976567306080530311014374894739722017870327178656 : Int) * 5 * 76390813684613437235593792043239320527383336510205412349345724859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH3)) = N3.frac (15514533246024445585976567306080530311014374894739722017870327178656) (76390813684613437235593792043239320527383336510205412349345724859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15514533246024445585976567306080530311014374894739722017870327178656 : Int) * 76390813684613437235593792043239320527383336510205412349345724859375 = (15514533246024445585976567306080530311014374894739722017870327178656 : Int) * 76390813684613437235593792043239320527383336510205412349345724859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH3)) = q11EdgeS000G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 2 3 q11EdgeS000G004082F04LogH3 q11EdgeS000G004082F04LogH2 q11EdgeS000G004082F04LogH3_exact hBridge32
theorem q11EdgeS000G004082F04LogH1_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 1 5 = q11EdgeS000G004082F04LogH1 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH1 = N3.frac (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269) (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH2 = N3.frac (15514533246024445585976567306080530311014374894739722017870327178656) (76390813684613437235593792043239320527383336510205412349345724859375) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76390813684613437235593792043239320527383336510205412349345724859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (15514533246024445585976567306080530311014374894739722017870327178656 : Int) * (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) = (4753572095413191855427694789593034695216272166267517863516044074240633773288522704074144 : Int) * 14384360380395460356225 * 76390813684613437235593792043239320527383336510205412349345724859375 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH2) = N3.frac (4753572095413191855427694789593034695216272166267517863516044074240633773288522704074144) (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 + (4753572095413191855427694789593034695216272166267517863516044074240633773288522704074144 : Int) * 3) * (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) = (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269 : Int) * 3 * 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH2)) = N3.frac (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269) (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269 : Int) * 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 = (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269 : Int) * 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH2)) = q11EdgeS000G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 1 4 q11EdgeS000G004082F04LogH2 q11EdgeS000G004082F04LogH1 q11EdgeS000G004082F04LogH2_exact hBridge32
theorem q11EdgeS000G004082F04LogH0_exact : hsum (q11EdgeS000G004082F04LogY ^ 2) 0 6 = q11EdgeS000G004082F04LogH0 := by
  have hBridge1 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt2 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge6 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge8 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082F04LogH0 = N3.frac (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556) (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082F04LogH1 = N3.frac (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269) (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375) := rfl
  have hInt19 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (306394786103621970049 : Int) * (371031236692454818715203329033373211129560126522364907257831458842630665793644947881027269 : Int) * (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) = (113682036404147029690702501994860495904215684245059152862218263604675304671762415021226509149287407683670266181 : Int) * 14384360380395460356225 * 1098832993791124880579326902731340529303031563068292168182946244305170096061069275530859375 := rfl
  have hBridge23 : ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH1) = N3.frac (113682036404147029690702501994860495904215684245059152862218263604675304671762415021226509149287407683670266181) (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 + (113682036404147029690702501994860495904215684245059152862218263604675304671762415021226509149287407683670266181 : Int) * 1) * (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) = (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556 : Int) * 1 * 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH1)) = N3.frac (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556) (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556 : Int) * 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 = (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556 : Int) * 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082F04LogY ^ 2) * q11EdgeS000G004082F04LogH1)) = q11EdgeS000G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 0 5 q11EdgeS000G004082F04LogH1 q11EdgeS000G004082F04LogH0 q11EdgeS000G004082F04LogH1_exact hBridge32
theorem q11EdgeS000G004082F04LogP0_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F04LogP0 := by
  have hBridge1 : q11EdgeS000G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082F04LogP1_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F04LogP1 := by
  have hBridge1 : q11EdgeS000G004082F04LogP1 = N3.frac (306394786103621970049) (14384360380395460356225) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (306394786103621970049 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 1 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP0 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (306394786103621970049 : Int) * 14384360380395460356225 = (306394786103621970049 : Int) * 14384360380395460356225 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP0 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 0 q11EdgeS000G004082F04LogP0 q11EdgeS000G004082F04LogP1 q11EdgeS000G004082F04LogP0_exact hBridge19
theorem q11EdgeS000G004082F04LogP2_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F04LogP2 := by
  have hBridge1 : q11EdgeS000G004082F04LogP2 = N3.frac (93877764951484258686861041704835853062401) (206909823553090632960043541624345603896250625) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP1 = N3.frac (306394786103621970049) (14384360380395460356225) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206909823553090632960043541624345603896250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306394786103621970049 : Int) * (306394786103621970049 : Int) * (206909823553090632960043541624345603896250625 : Int) = (93877764951484258686861041704835853062401 : Int) * 14384360380395460356225 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP1 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (93877764951484258686861041704835853062401) (206909823553090632960043541624345603896250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206909823553090632960043541624345603896250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (206909823553090632960043541624345603896250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93877764951484258686861041704835853062401 : Int) * 206909823553090632960043541624345603896250625 = (93877764951484258686861041704835853062401 : Int) * 206909823553090632960043541624345603896250625 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP1 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 1 q11EdgeS000G004082F04LogP1 q11EdgeS000G004082F04LogP2 q11EdgeS000G004082F04LogP1_exact hBridge19
theorem q11EdgeS000G004082F04LogP3_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F04LogP3 := by
  have hBridge1 : q11EdgeS000G004082F04LogP3 = N3.frac (28763657712196118770799193676635139297545239705679481350027649) (2976265468231692359828329560126207293274675448449561520104378890625) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP2 = N3.frac (93877764951484258686861041704835853062401) (206909823553090632960043541624345603896250625) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (206909823553090632960043541624345603896250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2976265468231692359828329560126207293274675448449561520104378890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93877764951484258686861041704835853062401 : Int) * (306394786103621970049 : Int) * (2976265468231692359828329560126207293274675448449561520104378890625 : Int) = (28763657712196118770799193676635139297545239705679481350027649 : Int) * 206909823553090632960043541624345603896250625 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP2 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (28763657712196118770799193676635139297545239705679481350027649) (2976265468231692359828329560126207293274675448449561520104378890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2976265468231692359828329560126207293274675448449561520104378890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2976265468231692359828329560126207293274675448449561520104378890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28763657712196118770799193676635139297545239705679481350027649 : Int) * 2976265468231692359828329560126207293274675448449561520104378890625 = (28763657712196118770799193676635139297545239705679481350027649 : Int) * 2976265468231692359828329560126207293274675448449561520104378890625 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP2 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 2 q11EdgeS000G004082F04LogP2 q11EdgeS000G004082F04LogP3 q11EdgeS000G004082F04LogP2_exact hBridge19
theorem q11EdgeS000G004082F04LogP4_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F04LogP4 := by
  have hBridge1 : q11EdgeS000G004082F04LogP4 = N3.frac (8813034752286126278762476076806977448105200640331543400837157401084533129999884801) (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP3 = N3.frac (28763657712196118770799193676635139297545239705679481350027649) (2976265468231692359828329560126207293274675448449561520104378890625) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (2976265468231692359828329560126207293274675448449561520104378890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28763657712196118770799193676635139297545239705679481350027649 : Int) * (306394786103621970049 : Int) * (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 : Int) = (8813034752286126278762476076806977448105200640331543400837157401084533129999884801 : Int) * 2976265468231692359828329560126207293274675448449561520104378890625 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP3 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (8813034752286126278762476076806977448105200640331543400837157401084533129999884801) (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8813034752286126278762476076806977448105200640331543400837157401084533129999884801 : Int) * 42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 = (8813034752286126278762476076806977448105200640331543400837157401084533129999884801 : Int) * 42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP3 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 3 q11EdgeS000G004082F04LogP3 q11EdgeS000G004082F04LogP4 q11EdgeS000G004082F04LogP3_exact hBridge19
theorem q11EdgeS000G004082F04LogP5_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F04LogP5 := by
  have hBridge1 : q11EdgeS000G004082F04LogP5 = N3.frac (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249) (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP4 = N3.frac (8813034752286126278762476076806977448105200640331543400837157401084533129999884801) (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8813034752286126278762476076806977448105200640331543400837157401084533129999884801 : Int) * (306394786103621970049 : Int) * (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 : Int) = (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249 : Int) * 42811675082771099243350398807714566076741489470193201357777126401500133612768932812890625 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP4 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249) (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249 : Int) * 615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 = (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249 : Int) * 615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP4 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 4 q11EdgeS000G004082F04LogP4 q11EdgeS000G004082F04LogP5 q11EdgeS000G004082F04LogP4_exact hBridge19
theorem q11EdgeS000G004082F04LogP6_exact : (q11EdgeS000G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F04LogP6 := by
  have hBridge1 : q11EdgeS000G004082F04LogP6 = N3.frac (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201) (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625) := rfl
  have hBridge2 : q11EdgeS000G004082F04LogP5 = N3.frac (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249) (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625) := rfl
  have hBridge3 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hInt4 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge8 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge10 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge9.trans hBridge8
  have hInt11 : (615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2700267897850494695092594313919550539334990696363221761902783874465103222017705055741043872222672325249 : Int) * (306394786103621970049 : Int) * (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 : Int) = (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201 : Int) * 615818562878976140843919070333798819298166938216063766669291191808510190585113794461516557902236317834462890625 * 14384360380395460356225 := rfl
  have hBridge15 : (q11EdgeS000G004082F04LogP5 * (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201) (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201 : Int) * 8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 = (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201 : Int) * 8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 := rfl
  have hBridge19 : (q11EdgeS000G004082F04LogP5 * (q11EdgeS000G004082F04LogY ^ 2)) = q11EdgeS000G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04LogY ^ 2) 5 q11EdgeS000G004082F04LogP5 q11EdgeS000G004082F04LogP6 q11EdgeS000G004082F04LogP5_exact hBridge19
def q11EdgeS000G004082F04LogPositive : QI := ⟨((2124745486965 : Rat) / 549755813888), ((4249490973993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F04LogPositive_exact : logPos q11EdgeS000G004082F04LogArgument q11EdgeS000G004082F04LogK = q11EdgeS000G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082F04LogArgument q11EdgeS000G004082F04LogK q11EdgeS000G004082F04LogDown q11EdgeS000G004082F04LogUp q11EdgeS000G004082F04LogY q11EdgeS000G004082F04LogH0 q11EdgeS000G004082F04LogP6 q11EdgeS000G004082F04LogPositive
    q11EdgeS000G004082F04LogDown_exact q11EdgeS000G004082F04LogUp_exact q11EdgeS000G004082F04LogY_exact q11EdgeS000G004082F04LogH0_exact q11EdgeS000G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04LogDown = N3.frac (51215340479) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G004082F04LogUp = N3.frac (819445447665) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082F04LogY = N3.frac (-17504136257) (119934817215) := rfl
  have hBridge7 : q11EdgeS000G004082F04LogH0 = N3.frac (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556) (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375) := rfl
  have hBridge8 : q11EdgeS000G004082F04LogP6 = N3.frac (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201) (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51215340479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51215340478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119934817215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119934817214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17504136257 : Int) * 1 < (0 : Int) * 119934817215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17504136256 rfl
  have hBridge16 : q11EdgeS000G004082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082F04LogY) = N3.frac (17504136257) (119934817215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17504136257) (119934817215))
  have hInt18 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17504136257 : Int) * (15919691816964534644684625307229030191223833765124029164040692186689770196356349806200151495306686232101551125556 : Int) * (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) = (-278660454733595118557156762170727431573148751810648340992210080728413019305039191934882995187890531809851478362783938883892 : Int) * 119934817215 * 15806009780560387614993922805234169695319618080878970011178473923085094891684587391178924986157398824417880859375 := rfl
  have hBridge22 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0) = N3.frac (-278660454733595118557156762170727431573148751810648340992210080728413019305039191934882995187890531809851478362783938883892) (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-278660454733595118557156762170727431573148751810648340992210080728413019305039191934882995187890531809851478362783938883892 : Int) * (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) = (-557320909467190237114313524341454863146297503621296681984420161456826038610078383869765990375781063619702956725567877767784 : Int) * 1 * 1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) = N3.frac (-557320909467190237114313524341454863146297503621296681984420161456826038610078383869765990375781063619702956725567877767784) (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1062401337199609976113937856437680300073089034411771458508082679930259312460191454822801045706801714214572475844403336502297872145934378662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17504136257 : Int) * (827348004984379261332370837772915703994408426506712512324989836658021446067568330732507239279991355070242486459693064467201 : Int) * (1062401337199609976113937856437680300073089034411771458508082679930259312460191454822801045706801714214572475844403336502297872145934378662109375 : Int) = (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 119934817215 * 8858156137388414963566656705457341118882606823438193026707758925317667708759608124799033952542816773696889615461472452808105712890625 := rfl
  have hBridge32 : ((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) = N3.frac (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657) (1062401337199609976113937856437680300073089034411771458508082679930259312460191454822801045706801714214572475844403336502297872145934378662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (119934817215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17504136257 : Int) * (-17504136257 : Int) * (14384360380395460356225 : Int) = (306394786103621970049 : Int) * 119934817215 * 119934817215 := rfl
  have hBridge37 : (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) = N3.frac (306394786103621970049) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082F04LogY ^ 2) = (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogY) := pow_two q11EdgeS000G004082F04LogY
  have hBridge39 : (q11EdgeS000G004082F04LogY ^ 2) = N3.frac (306394786103621970049) (14384360380395460356225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14384360380395460356225 - (306394786103621970049 : Int) * 1) * (14384360380395460356225 : Int) = (14077965594291838386176 : Int) * 1 * 14384360380395460356225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2)) = N3.frac (14077965594291838386176) (14384360380395460356225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1062401337199609976113937856437680300073089034411771458508082679930259312460191454822801045706801714214572475844403336502297872145934378662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14384360380395460356225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1039771604499703350491462383501359165649813443037389635557053542036071137021284231338195813685187272038523716776729344465348883539558400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14077965594291838386176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 14384360380395460356225 * (1039771604499703350491462383501359165649813443037389635557053542036071137021284231338195813685187272038523716776729344465348883539558400000000000 : Int) = (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 1062401337199609976113937856437680300073089034411771458508082679930259312460191454822801045706801714214572475844403336502297872145934378662109375 * (14077965594291838386176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))) = N3.frac (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657) (1039771604499703350491462383501359165649813443037389635557053542036071137021284231338195813685187272038523716776729344465348883539558400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1039771604499703350491462383501359165649813443037389635557053542036071137021284231338195813685187272038523716776729344465348883539558400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * (519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 : Int) = (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 1 * 1039771604499703350491462383501359165649813443037389635557053542036071137021284231338195813685187272038523716776729344465348883539558400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2)))) = N3.frac (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657) (519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G004082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G004082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819445447665 : Int) * 68719476736 - (51215340479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819445447664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51215340479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (819445447664 : Int) = (1 : Int) * 1099511627776 * (51215340479 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) / q11EdgeS000G004082F04LogDown) = N3.frac (1) (819445447664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-557320909467190237114313524341454863146297503621296681984420161456826038610078383869765990375781063619702956725567877767784 : Int) * 519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 - (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625) * (8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000 : Int) = (-2353783376760585187477252733931225322677584304637735594427543006618484143419036547312170509808616353239658902900613635015046342574586673288788713 : Int) * 1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 * 519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) = N3.frac (-2353783376760585187477252733931225322677584304637735594427543006618484143419036547312170509808616353239658902900613635015046342574586673288788713) (8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2353783376760585187477252733931225322677584304637735594427543006618484143419036547312170509808616353239658902900613635015046342574586673288788713 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000) * (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Int) = (1510900310272383943569710495224905992324914532931694771194961013473821030487152709961926022054650847260980561878714162105299607986983494274869658636543707 : Int) * 8006241354647715798784260352960465575503563511387900193789312273677747755063888581304107765375941994696632619180815952383186403254599680000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogK : Rat) * L2.lo)) = N3.frac (1510900310272383943569710495224905992324914532931694771194961013473821030487152709961926022054650847260980561878714162105299607986983494274869658636543707) (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-557320909467190237114313524341454863146297503621296681984420161456826038610078383869765990375781063619702956725567877767784 : Int) * 519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 + (14482012211203689746926830509230358906893204263682466340863413967002180903994892889799847335595871252931592289020944938831771411406657 : Int) * 1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625) * (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) = (-11768916881572696056860895448629394714966446251527124515530615216599454966176846877345639044013905276516530341551602962566006192292840569087318387 : Int) * 1895690893930012348873845924981580187680450635533828354828156776707854824725121212193738071574984033226414419646787744140625 * 519885802249851675245731191750679582824906721518694817778526771018035568510642115669097906842593636019261858388364672232674441769779200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) = N3.frac (-11768916881572696056860895448629394714966446251527124515530615216599454966176846877345639044013905276516530341551602962566006192292840569087318387) (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819445447664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11768916881572696056860895448629394714966446251527124515530615216599454966176846877345639044013905276516530341551602962566006192292840569087318387 : Int) * 819445447664 + (1 : Int) * 40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000) * (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) = (-11768916881523844474504369000921658850901213713676190050061653966885468463841320811234577797237857387916102359745025198791651552897614969087318387 : Int) * 40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 * 819445447664 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) / q11EdgeS000G004082F04LogDown)) = N3.frac (-11768916881523844474504369000921658850901213713676190050061653966885468463841320811234577797237857387916102359745025198791651552897614969087318387) (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11768916881523844474504369000921658850901213713676190050061653966885468463841320811234577797237857387916102359745025198791651552897614969087318387 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000) * (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Int) = (1510900310294640598483012076371135477055873865159246547458058356945975222470234167906619451590365115187946532461910658551827724574393092672605213032028453 : Int) * 40031206773238578993921301764802327877517817556939500968946561368388738775319442906520538826879709973483163095904079761915932016272998400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) / q11EdgeS000G004082F04LogDown)) + ((q11EdgeS000G004082F04LogK : Rat) * L2.hi)) = N3.frac (1510900310294640598483012076371135477055873865159246547458058356945975222470234167906619451590365115187946532461910658551827724574393092672605213032028453) (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249490973930 : Int) * 390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 ≤ (1510900310272383943569710495224905992324914532931694771194961013473821030487152709961926022054650847260980561878714162105299607986983494274869658636543707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137267981176637914634883871294314602489158867153779367612216964753509287142960956434457246101050215628246557099480662149820812771435137699628042139205632 rfl
  have hInt115 : (1510900310272383943569710495224905992324914532931694771194961013473821030487152709961926022054650847260980561878714162105299607986983494274869658636543707 : Int) * 1099511627776 < ((4249490973930 : Int)+1) * 390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253661772468270083352628841252583130689726069925707946537651798609661989959767978199532390880196952081549957508957616775139460824980862300371957860794367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogK : Rat) * L2.lo))) = N3.frac (4249490973930) 1099511627776 := root129_rdn_cert (4249490973930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249490973993 : Int)-1) * 390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 < (1510900310294640598483012076371135477055873865159246547458058356945975222470234167906619451590365115187946532461910658551827724574393092672605213032028453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371074127765271679894428334769487944971722322583884450929976992816793383946927099232250408470269218510974492558636581576517571334304023468852781177110527 rfl
  have hInt119 : (1510900310294640598483012076371135477055873865159246547458058356945975222470234167906619451590365115187946532461910658551827724574393092672605213032028453 : Int) * 1099511627776 ≤ (4249490973993 : Int) * 390929753644907997987512712546897733178884937079487314149868763363171277102728934633989636981247167709796514608438278924960273596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19855625879636318093084377777409788207162614495602863219891770546377893155801835401739228510977949198822022049801697348442702262111976531147218822889472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) / q11EdgeS000G004082F04LogDown)) + ((q11EdgeS000G004082F04LogK : Rat) * L2.hi))) = N3.frac (4249490973993) 1099511627776 := root129_rup_cert (4249490973993 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082F04LogPositive.lo = N3.frac (2124745486965) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G004082F04LogPositive.hi = N3.frac (4249490973993) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249490973930 : Int) * 549755813888 = (2124745486965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogK : Rat) * L2.lo))) = q11EdgeS000G004082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249490973993 : Int) * 1099511627776 = (4249490973993 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082F04LogY * q11EdgeS000G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082F04LogY) * q11EdgeS000G004082F04LogP6) / ((1 : Rat) - (q11EdgeS000G004082F04LogY ^ 2))))) + ((q11EdgeS000G004082F04LogUp - q11EdgeS000G004082F04LogDown) / q11EdgeS000G004082F04LogDown)) + ((q11EdgeS000G004082F04LogK : Rat) * L2.hi))) = q11EdgeS000G004082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082F04LogValue : QI := ⟨((2124745486965 : Rat) / 549755813888), ((4249490973993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082F04LogValue_exact : logI q11EdgeS000G004082F04LogArgument = q11EdgeS000G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082F04LogArgument q11EdgeS000G004082F04LogK q11EdgeS000G004082F04LogPositive q11EdgeS000G004082F04LogValue q11EdgeS000G004082F04LogK_exact q11EdgeS000G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04LogArgument = N3.frac (119247847950658121986780358589747220427881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (119247847950658121986780358589747220427881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119247847950658121986780358589747220427880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F04LogPositive.lo = N3.frac (2124745486965) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G004082F04LogPositive.hi = N3.frac (4249490973993) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082F04LogValue.lo = N3.frac (2124745486965) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G004082F04LogValue.hi = N3.frac (4249490973993) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124745486965 : Int) * 549755813888 = (2124745486965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G004082F04LogPositive.lo = q11EdgeS000G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249490973993 : Int) * 1099511627776 = (4249490973993 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082F04LogPositive.hi = q11EdgeS000G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082F04AtanMagnitude : Rat := ((345322590881196044141 : Rat) / 395193315000000000)
def q11EdgeS000G004082F04AtanReduced : Rat := ((395193315000000000 : Rat) / 345322590881196044141)
def q11EdgeS000G004082F04AtanRatio : Rat := ((395193315000000000 : Rat) / 345322590881196044141)
def q11EdgeS000G004082F04AtanDown : Rat := ((1258300663 : Rat) / 1099511627776)
def q11EdgeS000G004082F04AtanUp : Rat := ((157287583 : Rat) / 137438953472)
def q11EdgeS000G004082F04AtanIndex : Nat := 0
theorem q11EdgeS000G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082F04AtanArgument = q11EdgeS000G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082F04AtanArgument = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (345322590881196044141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345322590881196044141 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082F04AtanMagnitude = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (345322590881196044141 : Int) * 395193315000000000 = (345322590881196044141 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082F04AtanArgument = q11EdgeS000G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082F04AtanMagnitude = q11EdgeS000G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G004082F04AtanMagnitude = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (345322590881196044141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344927397566196044140 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (345322590881196044141 : Int) = (395193315000000000 : Int) * 1 * (345322590881196044141 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082F04AtanMagnitude) = N3.frac (395193315000000000) (345322590881196044141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082F04AtanReduced = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hInt14 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 345322590881196044141 = (395193315000000000 : Int) * 345322590881196044141 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082F04AtanMagnitude) = q11EdgeS000G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082F04AtanIndex_exact : atIdx q11EdgeS000G004082F04AtanReduced = q11EdgeS000G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G004082F04AtanReduced = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (345322590881196044141 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345322590881196044140 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 345322590881196044141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342161044361196044140 rfl
  have hBridge13 : q11EdgeS000G004082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082F04AtanIndex]
theorem q11EdgeS000G004082F04AtanRatio_exact : (q11EdgeS000G004082F04AtanReduced - (q11EdgeS000G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082F04AtanReduced * ((q11EdgeS000G004082F04AtanIndex : Rat) / 4)) = q11EdgeS000G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G004082F04AtanReduced = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 345322590881196044141) * (345322590881196044141 : Int) = (395193315000000000 : Int) * 345322590881196044141 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082F04AtanReduced - ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (345322590881196044141) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 345322590881196044141 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082F04AtanReduced * ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082F04AtanReduced * ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (345322590881196044141 : Int) = (395193315000000000 : Int) * 345322590881196044141 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F04AtanReduced - ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F04AtanReduced * ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (345322590881196044141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082F04AtanRatio = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hInt35 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (345322590881196044141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 345322590881196044141 = (395193315000000000 : Int) * 345322590881196044141 := rfl
  have hBridge38 : ((q11EdgeS000G004082F04AtanReduced - ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082F04AtanReduced * ((q11EdgeS000G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082F04AtanDown_exact : rdn q11EdgeS000G004082F04AtanRatio = q11EdgeS000G004082F04AtanDown := by
  have hBridge1 : q11EdgeS000G004082F04AtanRatio = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hInt2 : 0 < (345322590881196044141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1258300663 : Int) * 345322590881196044141 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7156780864402434517 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((1258300663 : Int)+1) * 345322590881196044141 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338165810016793609623 rfl
  have hBridge5 : (rdn q11EdgeS000G004082F04AtanRatio) = N3.frac (1258300663) 1099511627776 := root129_rdn_cert (1258300663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1258300663 : Int) * 1099511627776 = (1258300663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082F04AtanRatio) = q11EdgeS000G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082F04AtanUp_exact : rup q11EdgeS000G004082F04AtanRatio = q11EdgeS000G004082F04AtanUp := by
  have hBridge1 : q11EdgeS000G004082F04AtanRatio = N3.frac (395193315000000000) (345322590881196044141) := rfl
  have hInt2 : 0 < (345322590881196044141 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1258300664 : Int)-1) * 345322590881196044141 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7156780864402434516 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (1258300664 : Int) * 345322590881196044141 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338165810016793609624 rfl
  have hBridge5 : (rup q11EdgeS000G004082F04AtanRatio) = N3.frac (1258300664) 1099511627776 := root129_rup_cert (1258300664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082F04AtanUp = N3.frac (157287583) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1258300664 : Int) * 137438953472 = (157287583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082F04AtanRatio) = q11EdgeS000G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082F04AtanH0 : Rat := ((8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G004082F04AtanH1 : Rat := ((2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G004082F04AtanH2 : Rat := ((1224423870449920748729632219580739108767268257563966627483887028008118737013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082F04AtanH3 : Rat := ((144688514708900323180293703111121760638571793400479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082F04AtanH4 : Rat := ((13298169765875894365611815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082F04AtanP1 : Rat := ((1583320558506239569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082F04AtanP2 : Rat := ((2506903990988510397997797505221305761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082F04AtanP3 : Rat := ((3969232627133449250869078216572429222987643716065857009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082F04AtanP4 : Rat := ((6284567620034121422771485961052438516541217702754855931384828849851789121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082F04AtanP5 : Rat := ((9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082F04AtanP6 : Rat := ((15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082F04AtanH6_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 6 0 = q11EdgeS000G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082F04AtanH5_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 5 1 = q11EdgeS000G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1583320558506239569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH6)) = q11EdgeS000G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 5 0 q11EdgeS000G004082F04AtanH6 q11EdgeS000G004082F04AtanH5 q11EdgeS000G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_052e0b0f6dde467d : q11EdgeS000G004082F04AtanH4 = N3.frac (13298169765875894365611815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanH4_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 4 2 = q11EdgeS000G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH4 = N3.frac (13298169765875894365611815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_052e0b0f6dde467d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1583320558506239569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1583320558506239569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH5) = N3.frac (-1583320558506239569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1583320558506239569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298169765875894365611815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH5)) = N3.frac (13298169765875894365611815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298169765875894365611815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298169765875894365611815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH5)) = q11EdgeS000G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 4 1 q11EdgeS000G004082F04AtanH5 q11EdgeS000G004082F04AtanH4 q11EdgeS000G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58713ef145636997 : q11EdgeS000G004082F04AtanH3 = N3.frac (144688514708900323180293703111121760638571793400479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanH3_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 3 3 = q11EdgeS000G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH3 = N3.frac (144688514708900323180293703111121760638571793400479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58713ef145636997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH4 = N3.frac (13298169765875894365611815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_052e0b0f6dde467d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1583320558506239569 : Int) * (13298169765875894365611815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21055265580817410156475398608329623646907735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH4) = N3.frac (-21055265580817410156475398608329623646907735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21055265580817410156475398608329623646907735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688514708900323180293703111121760638571793400479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH4)) = N3.frac (144688514708900323180293703111121760638571793400479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688514708900323180293703111121760638571793400479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688514708900323180293703111121760638571793400479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH4)) = q11EdgeS000G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 3 2 q11EdgeS000G004082F04AtanH4 q11EdgeS000G004082F04AtanH3 q11EdgeS000G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9dec09bc696ae975 : q11EdgeS000G004082F04AtanH2 = N3.frac (1224423870449920748729632219580739108767268257563966627483887028008118737013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanH2_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 2 4 = q11EdgeS000G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH2 = N3.frac (1224423870449920748729632219580739108767268257563966627483887028008118737013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dec09bc696ae975
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH3 = N3.frac (144688514708900323180293703111121760638571793400479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58713ef145636997
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1583320558506239569 : Int) * (144688514708900323180293703111121760638571793400479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-229088299918334318589686820684540235616594167462098877213897533353551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH3) = N3.frac (-229088299918334318589686820684540235616594167462098877213897533353551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-229088299918334318589686820684540235616594167462098877213897533353551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423870449920748729632219580739108767268257563966627483887028008118737013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH3)) = N3.frac (1224423870449920748729632219580739108767268257563966627483887028008118737013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423870449920748729632219580739108767268257563966627483887028008118737013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423870449920748729632219580739108767268257563966627483887028008118737013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH3)) = q11EdgeS000G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 2 3 q11EdgeS000G004082F04AtanH3 q11EdgeS000G004082F04AtanH2 q11EdgeS000G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_474b83ac936095f2 : q11EdgeS000G004082F04AtanH1 = N3.frac (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanH1_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 1 5 = q11EdgeS000G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH1 = N3.frac (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474b83ac936095f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH2 = N3.frac (1224423870449920748729632219580739108767268257563966627483887028008118737013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dec09bc696ae975
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1583320558506239569 : Int) * (1224423870449920748729632219580739108767268257563966627483887028008118737013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1938655486409140043384258792962400684114880596825653365337729600622602710721199371180285467397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH2) = N3.frac (-1938655486409140043384258792962400684114880596825653365337729600622602710721199371180285467397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1938655486409140043384258792962400684114880596825653365337729600622602710721199371180285467397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH2)) = N3.frac (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH2)) = q11EdgeS000G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 1 4 q11EdgeS000G004082F04AtanH2 q11EdgeS000G004082F04AtanH1 q11EdgeS000G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c15e475860efcfd : q11EdgeS000G004082F04AtanH0 = N3.frac (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanH0_exact : hsum (-q11EdgeS000G004082F04AtanDown ^ 2) 0 6 = q11EdgeS000G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge8 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (-1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082F04AtanH0 = N3.frac (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c15e475860efcfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082F04AtanH1 = N3.frac (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474b83ac936095f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1583320558506239569 : Int) * (2467063087833164736026206686367039729965439608441337123635467719305063160673929114077150030126277883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3906151706098134355031406733153897983668417530256219937133495005173998867117897254930426464996223372174082645064152427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH1) = N3.frac (-3906151706098134355031406733153897983668417530256219937133495005173998867117897254930426464996223372174082645064152427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3906151706098134355031406733153897983668417530256219937133495005173998867117897254930426464996223372174082645064152427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH1)) = N3.frac (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082F04AtanDown ^ 2)) * q11EdgeS000G004082F04AtanH1)) = q11EdgeS000G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082F04AtanDown ^ 2) 0 5 q11EdgeS000G004082F04AtanH1 q11EdgeS000G004082F04AtanH0 q11EdgeS000G004082F04AtanH1_exact hBridge33
theorem q11EdgeS000G004082F04AtanP0_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac2c74dbd2651056 : q11EdgeS000G004082F04AtanP1 = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP1_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP1 = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac2c74dbd2651056
  have hBridge2 : q11EdgeS000G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP0 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1583320558506239569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1583320558506239569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP0 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 0 q11EdgeS000G004082F04AtanP0 q11EdgeS000G004082F04AtanP1 q11EdgeS000G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c0b47042b1b2249 : q11EdgeS000G004082F04AtanP2 = N3.frac (2506903990988510397997797505221305761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP2_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP2 = N3.frac (2506903990988510397997797505221305761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c0b47042b1b2249
  have hBridge2 : q11EdgeS000G004082F04AtanP1 = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac2c74dbd2651056
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1583320558506239569 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2506903990988510397997797505221305761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP1 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (2506903990988510397997797505221305761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2506903990988510397997797505221305761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2506903990988510397997797505221305761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP1 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 1 q11EdgeS000G004082F04AtanP1 q11EdgeS000G004082F04AtanP2 q11EdgeS000G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c355476af44a1ca : q11EdgeS000G004082F04AtanP3 = N3.frac (3969232627133449250869078216572429222987643716065857009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP3_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP3 = N3.frac (3969232627133449250869078216572429222987643716065857009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c355476af44a1ca
  have hBridge2 : q11EdgeS000G004082F04AtanP2 = N3.frac (2506903990988510397997797505221305761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c0b47042b1b2249
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2506903990988510397997797505221305761 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3969232627133449250869078216572429222987643716065857009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP2 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (3969232627133449250869078216572429222987643716065857009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3969232627133449250869078216572429222987643716065857009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3969232627133449250869078216572429222987643716065857009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP2 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 2 q11EdgeS000G004082F04AtanP2 q11EdgeS000G004082F04AtanP3 q11EdgeS000G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4270c8aa42bdcb84 : q11EdgeS000G004082F04AtanP4 = N3.frac (6284567620034121422771485961052438516541217702754855931384828849851789121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP4_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP4 = N3.frac (6284567620034121422771485961052438516541217702754855931384828849851789121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4270c8aa42bdcb84
  have hBridge2 : q11EdgeS000G004082F04AtanP3 = N3.frac (3969232627133449250869078216572429222987643716065857009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c355476af44a1ca
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3969232627133449250869078216572429222987643716065857009 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6284567620034121422771485961052438516541217702754855931384828849851789121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP3 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (6284567620034121422771485961052438516541217702754855931384828849851789121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6284567620034121422771485961052438516541217702754855931384828849851789121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6284567620034121422771485961052438516541217702754855931384828849851789121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP3 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 3 q11EdgeS000G004082F04AtanP3 q11EdgeS000G004082F04AtanP4 q11EdgeS000G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b1051671b05c2ce : q11EdgeS000G004082F04AtanP5 = N3.frac (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP5_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP5 = N3.frac (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1051671b05c2ce
  have hBridge2 : q11EdgeS000G004082F04AtanP4 = N3.frac (6284567620034121422771485961052438516541217702754855931384828849851789121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4270c8aa42bdcb84
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6284567620034121422771485961052438516541217702754855931384828849851789121 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP4 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP4 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 4 q11EdgeS000G004082F04AtanP4 q11EdgeS000G004082F04AtanP5 q11EdgeS000G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5fcbfe28903486a1 : q11EdgeS000G004082F04AtanP6 = N3.frac (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanP6_exact : (q11EdgeS000G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G004082F04AtanP6 = N3.frac (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5fcbfe28903486a1
  have hBridge2 : q11EdgeS000G004082F04AtanP5 = N3.frac (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1051671b05c2ce
  have hBridge3 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1258300663 : Int) * (1258300663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583320558506239569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082F04AtanDown ^ 2) = (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanDown) := pow_two q11EdgeS000G004082F04AtanDown
  have hBridge10 : (q11EdgeS000G004082F04AtanDown ^ 2) = N3.frac (1583320558506239569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9950485114122653913459732452700217057683470304138122051067625306643182298447784956493928849 : Int) * (1583320558506239569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082F04AtanP5 * (q11EdgeS000G004082F04AtanDown ^ 2)) = N3.frac (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082F04AtanP5 * (q11EdgeS000G004082F04AtanDown ^ 2)) = q11EdgeS000G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082F04AtanDown ^ 2) 5 q11EdgeS000G004082F04AtanP5 q11EdgeS000G004082F04AtanP6 q11EdgeS000G004082F04AtanP5_exact hBridge19
def q11EdgeS000G004082F04AtanSeries : QI := ⟨((176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Rat) / (45045 * 2 ^ 520)), ((176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082F04AtanShifted : QI := ⟨((176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Rat) / (45045 * 2 ^ 520)), ((176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082F04AtanPositive : QI := ⟨((4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082F04AtanValue : QI := ⟨((107865657879 : Rat) / 68719476736), ((862925263033 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_116a778510c48e33 : q11EdgeS000G004082F04AtanSeries.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae5b05b6e4d498ea : q11EdgeS000G004082F04AtanSeries.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanSeries_exact : atser q11EdgeS000G004082F04AtanRatio = q11EdgeS000G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082F04AtanRatio q11EdgeS000G004082F04AtanDown q11EdgeS000G004082F04AtanUp q11EdgeS000G004082F04AtanH0 q11EdgeS000G004082F04AtanP6 q11EdgeS000G004082F04AtanSeries
    q11EdgeS000G004082F04AtanDown_exact q11EdgeS000G004082F04AtanUp_exact q11EdgeS000G004082F04AtanH0_exact q11EdgeS000G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04AtanDown = N3.frac (1258300663) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082F04AtanUp = N3.frac (157287583) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G004082F04AtanH0 = N3.frac (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c15e475860efcfd
  have hBridge7 : q11EdgeS000G004082F04AtanP6 = N3.frac (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5fcbfe28903486a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1258300663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258300663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1258300663 : Int) * (8947491921419432165023404899583702990654446903735729215738297536918338836289487621494466218689212589702032316802925000395413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (11258635016909215394332475795663621897135573342868965248951969825195612734561710734056779893807739192570014236680546568336823440058819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) = N3.frac (11258635016909215394332475795663621897135573342868965248951969825195612734561710734056779893807739192570014236680546568336823440058819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1258300663 : Int) * (15754807648300703370214315427826034534202781158812529260159678819851075128762606854734609174191148033634426081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) = N3.frac (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat)) = N3.frac (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((11258635016909215394332475795663621897135573342868965248951969825195612734561710734056779893807739192570014236680546568336823440058819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) - ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat))) = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((11258635016909215394332475795663621897135573342868965248951969825195612734561710734056779893807739192570014236680546568336823440058819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19824284909294245874107007554924627903048255708577713860765823344885665395784798574920903412930604059453344637346791703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (176941109352266189034022895497012137434837701826539128521796728389690987947139731975644141266916219754271979572705306535175822778491844223183927987308906610767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) + ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat))) = N3.frac (176941109352266189034022895497012137434837701826539128521796728389690987947139731975644141266916219754271979572705306535175822778491844223183927987308906610767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((157287583 : Int) * 1099511627776 - (1258300663 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082F04AtanUp - q11EdgeS000G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((176941109352266189034022895497012137434837701826539128521796728389690987947139731975644141266916219754271979572705306535175822778491844223183927987308906610767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) + ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F04AtanUp - q11EdgeS000G004082F04AtanDown)) = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082F04AtanSeries.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_116a778510c48e33
  have hBridge52 : q11EdgeS000G004082F04AtanSeries.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae5b05b6e4d498ea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) - ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat))) = q11EdgeS000G004082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanH0) + ((q11EdgeS000G004082F04AtanDown * q11EdgeS000G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G004082F04AtanUp - q11EdgeS000G004082F04AtanDown)) = q11EdgeS000G004082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7209d3f09223818 : q11EdgeS000G004082F04AtanShifted.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af03e4bff42fca52 : q11EdgeS000G004082F04AtanShifted.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanShifted_exact : atanS q11EdgeS000G004082F04AtanReduced = q11EdgeS000G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082F04AtanReduced q11EdgeS000G004082F04AtanRatio q11EdgeS000G004082F04AtanIndex q11EdgeS000G004082F04AtanSeries q11EdgeS000G004082F04AtanShifted
    q11EdgeS000G004082F04AtanIndex_exact q11EdgeS000G004082F04AtanRatio_exact q11EdgeS000G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04AtanSeries.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_116a778510c48e33
  have hBridge5 : q11EdgeS000G004082F04AtanSeries.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae5b05b6e4d498ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082F04AtanSeries.lo) = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082F04AtanSeries.hi) = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082F04AtanShifted.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7209d3f09223818
  have hBridge17 : q11EdgeS000G004082F04AtanShifted.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af03e4bff42fca52
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082F04AtanSeries.lo) = q11EdgeS000G004082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082F04AtanSeries.hi) = q11EdgeS000G004082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5de6da585640af1 : q11EdgeS000G004082F04AtanPositive.lo = N3.frac (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_682b0d4437235a93 : q11EdgeS000G004082F04AtanPositive.hi = N3.frac (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082F04AtanPositive_exact : atanP q11EdgeS000G004082F04AtanMagnitude = q11EdgeS000G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082F04AtanMagnitude q11EdgeS000G004082F04AtanReduced q11EdgeS000G004082F04AtanShifted q11EdgeS000G004082F04AtanPositive
    q11EdgeS000G004082F04AtanReduced_exact q11EdgeS000G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04AtanMagnitude = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (345322590881196044141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344927397566196044140 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082F04AtanShifted.lo = N3.frac (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7209d3f09223818
  have hBridge24 : q11EdgeS000G004082F04AtanShifted.hi = N3.frac (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af03e4bff42fca52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (176941109492885352483006765559596184650870878068984731858140353880141713193464601950780483625235408166766975413599710647539584106817298287657468798930747588687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F04AtanShifted.hi) = N3.frac (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (176941109352266189034022895497012137297455407405130004614235166034063316579015319915200584211809063974214318379916652410973962126882758091172249650495640108977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F04AtanShifted.lo) = N3.frac (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082F04AtanPositive.lo = N3.frac (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5de6da585640af1
  have hBridge46 : q11EdgeS000G004082F04AtanPositive.hi = N3.frac (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682b0d4437235a93
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082F04AtanShifted.hi) = q11EdgeS000G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082F04AtanShifted.lo) = q11EdgeS000G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082F04AtanValue_exact : atanI q11EdgeS000G004082F04AtanArgument = q11EdgeS000G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082F04AtanArgument q11EdgeS000G004082F04AtanMagnitude q11EdgeS000G004082F04AtanPositive q11EdgeS000G004082F04AtanValue
    q11EdgeS000G004082F04AtanMagnitude_exact q11EdgeS000G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04AtanArgument = N3.frac (345322590881196044141) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (345322590881196044141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345322590881196044141 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082F04AtanPositive.lo = N3.frac (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5de6da585640af1
  have hBridge10 : q11EdgeS000G004082F04AtanPositive.hi = N3.frac (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682b0d4437235a93
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725850526064 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 432897517190911366502022450353059314025552335326263503967590982297479590475626394383837482882328962580525037917122180025328294995054087124633111367179188160112748749737951232 rfl
  have hInt13 : (4628899711859303568572051024508786856443052264117161817393860856167803198575407268503311832781378467303431881324036566783818540843815290802923869691153539449945477141009280557 : Int) * 1099511627776 < ((1725850526064 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2516100081462722844192860147518924762206420483953933564877906211220327346705344912110500543294078092596708775813396687946875531427134063477110559138089650239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082F04AtanPositive.lo) = N3.frac (1725850526064) 1099511627776 := root129_rdn_cert (1725850526064 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725850526066 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 432897533403197116517884938330231415427226432159009495652670583989410841953477565743931991948618821882297246481358978276717174660252947156258524434109294265878453218101428223 rfl
  have hInt17 : (4628899711861985666278312581068617375811830774676251632932718496826820120134357374138632722848551373918921925051294697988594282475256553588305007901870801680457209104375468499 : Int) * 1099511627776 ≤ (1725850526066 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2516100065250437094176997659541752660804746387121187573192826609528396095227493740750406034227788233294936567249159889695486651761935203445485146071159544134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082F04AtanPositive.hi) = N3.frac (1725850526066) 1099511627776 := root129_rup_cert (1725850526066 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082F04AtanValue.lo = N3.frac (107865657879) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G004082F04AtanValue.hi = N3.frac (862925263033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725850526064 : Int) * 68719476736 = (107865657879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082F04AtanPositive.lo) = q11EdgeS000G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725850526066 : Int) * 549755813888 = (862925263033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082F04AtanPositive.hi) = q11EdgeS000G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082F04 : EV := ⟨⟨((7094284630401 : Rat) / 1099511627776), ((1773571157655 : Rat) / 274877906944)⟩, ⟨((2124745486965 : Rat) / 1099511627776), ((4249490973993 : Rat) / 2199023255552)⟩, ⟨((107865657879 : Rat) / 68719476736), ((862925263033 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082F04AtU_exact : edge q11EdgeS000G004082F04U q11EdgeS000G004082Y = q11EdgeS000G004082F04 := by
  refine q11Edge082_exact q11EdgeS000G004082F04U q11EdgeS000G004082Y q11EdgeS000G004082F04LogArgument q11EdgeS000G004082F04AtanArgument q11EdgeS000G004082F04LogValue q11EdgeS000G004082F04AtanValue q11EdgeS000G004082F04
    q11EdgeS000G004082F04LogArgument_exact q11EdgeS000G004082F04AtanArgument_exact q11EdgeS000G004082F04LogValue_exact q11EdgeS000G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082F04U = N3.frac (345322590881196044141) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (345322590881196044141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345322590881196044141 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082F04LogValue.lo = N3.frac (2124745486965) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G004082F04LogValue.hi = N3.frac (4249490973993) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124745486965 : Int) * (1099511627776 : Int) = (2124745486965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) = N3.frac (2124745486965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249490973993 : Int) * (2199023255552 : Int) = (4249490973993 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) = N3.frac (4249490973993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082F04AtanValue.lo = N3.frac (107865657879) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G004082F04AtanValue.hi = N3.frac (862925263033) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124745486965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025233859189 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025233859189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (345322590881196044141 : Int) * (1025233859189 : Int) * (54976236293393598952421457920000 : Int) = (354036412514272800546757822461649 : Int) * 50000595632258045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (354036412514272800546757822461649) (54976236293393598952421457920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10737546151053437295394816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (107865657879 : Int) * (10737546151053437295394816 : Int) = (133211834099555871515625 : Int) * 10000119126451609 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.lo) = N3.frac (133211834099555871515625) (10737546151053437295394816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10737546151053437295394816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((354036412514272800546757822461649 : Int) * 10737546151053437295394816 + (133211834099555871515625 : Int) * 54976236293393598952421457920000) * (54976236293393598952421457920000 : Int) = (354718457104862526608917822461649 : Int) * 54976236293393598952421457920000 * 10737546151053437295394816 := rfl
  have hBridge57 : ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.lo)) = N3.frac (354718457104862526608917822461649) (54976236293393598952421457920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249490973993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050467718441 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050467718441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (345322590881196044141 : Int) * (2050467718441 : Int) * (109952472586787197904842915840000 : Int) = (708072825050300924319030995704181 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (708072825050300924319030995704181) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (862925263033 : Int) * (85900369208427498363158528 : Int) = (1065694672797681951234375 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.hi) = N3.frac (1065694672797681951234375) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((708072825050300924319030995704181 : Int) * 85900369208427498363158528 + (1065694672797681951234375 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (709436914231481957216610995704181 : Int) * 109952472586787197904842915840000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.hi)) = N3.frac (709436914231481957216610995704181) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54976236293393598952421457920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7094284630401 : Int) * 54976236293393598952421457920000 ≤ (354718457104862526608917822461649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42778614276864948656293097242624 rfl
  have hInt80 : (354718457104862526608917822461649 : Int) * 1099511627776 < ((7094284630401 : Int)+1) * 54976236293393598952421457920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12197622016528650296128360677375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.lo))) = N3.frac (7094284630401) 1099511627776 := root129_rdn_cert (7094284630401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7094284630620 : Int)-1) * 109952472586787197904842915840000 < (709436914231481957216610995704181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37887135693770201690890573971455 rfl
  have hInt84 : (709436914231481957216610995704181 : Int) * 1099511627776 ≤ (7094284630620 : Int) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72065336893016996213952341868544 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.hi))) = N3.frac (7094284630620) 1099511627776 := root129_rup_cert (7094284630620 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082F04.g.lo = N3.frac (7094284630401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7094284630401 : Int) * 1099511627776 = (7094284630401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.lo))) = q11EdgeS000G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082F04.g.hi = N3.frac (1773571157655) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7094284630620 : Int) * 274877906944 = (1773571157655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082F04AtanValue.hi))) = q11EdgeS000G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082F04.l.lo = N3.frac (2124745486965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124745486965 : Int) * 1099511627776 = (2124745486965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.lo) = q11EdgeS000G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082F04.l.hi = N3.frac (4249490973993) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249490973993 : Int) * 2199023255552 = (4249490973993 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082F04LogValue.hi) = q11EdgeS000G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082F04.a.lo = N3.frac (107865657879) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107865657879 : Int) * 68719476736 = (107865657879 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G004082F04AtanValue.lo = q11EdgeS000G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082F04.a.hi = N3.frac (862925263033) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862925263033 : Int) * 549755813888 = (862925263033 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082F04AtanValue.hi = q11EdgeS000G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082F04_exact : edge (q11EdgeS000G004082X + frequencyEdge 4) q11EdgeS000G004082Y = q11EdgeS000G004082F04 := by
  rw [q11EdgeS000G004082F04U_exact]
  exact q11EdgeS000G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
