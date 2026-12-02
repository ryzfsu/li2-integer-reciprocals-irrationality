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
def q11EdgeS000G004082E0U : Rat := ((120319910536034841641 : Rat) / 50000595632258045000)
def q11EdgeS000G004082E0LogArgument : Rat := ((14477037049155648782777096073091947572881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082E0AtanArgument : Rat := ((120319910536034841641 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082E0U_exact : q11EdgeS000G004082X = q11EdgeS000G004082E0U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082E0U = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120319910536034841641 : Int) * 50000595632258045000 = (120319910536034841641 : Int) * 50000595632258045000 := rfl
  have hBridge6 : q11EdgeS000G004082X = q11EdgeS000G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G004082E0LogArgument_exact : q11EdgeS000G004082E0U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082E0LogArgument := by
  have hBridge1 : q11EdgeS000G004082E0U = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120319910536034841641 : Int) * (120319910536034841641 : Int) * (2500059563580582286823785467222025000000 : Int) = (14476880871399428093552096073091947572881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082E0U * q11EdgeS000G004082E0U) = N3.frac (14476880871399428093552096073091947572881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0U ^ 2) = (q11EdgeS000G004082E0U * q11EdgeS000G004082E0U) := pow_two q11EdgeS000G004082E0U
  have hBridge8 : (q11EdgeS000G004082E0U ^ 2) = N3.frac (14476880871399428093552096073091947572881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14476880871399428093552096073091947572881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082E0U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082E0LogArgument = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 = (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082E0U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082E0AtanArgument_exact : q11EdgeS000G004082E0U / q11EdgeS000G004082Y = q11EdgeS000G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G004082E0U = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120319910536034841641 : Int) * 10000119126451609 * (395193315000000000 : Int) = (120319910536034841641 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082E0U / q11EdgeS000G004082Y) = N3.frac (120319910536034841641) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082E0AtanArgument = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120319910536034841641 : Int) * 395193315000000000 = (120319910536034841641 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082E0U / q11EdgeS000G004082Y) = q11EdgeS000G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082E0LogK : Int := 3
def q11EdgeS000G004082E0LogDown : Rat := ((795864566747 : Rat) / 1099511627776)
def q11EdgeS000G004082E0LogUp : Rat := ((198966141687 : Rat) / 274877906944)
def q11EdgeS000G004082E0LogY : Rat := ((-303647061029 : Rat) / 1895376194523)
theorem q11EdgeS000G004082E0LogK_exact : logRed q11EdgeS000G004082E0LogArgument = q11EdgeS000G004082E0LogK := by
  have hBridge1 : q11EdgeS000G004082E0LogArgument = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-964826873894455408233434316197969390479 : Int) * 14477037049155648782777096073091947572881 + (5587000647051120828450134875455859211000 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082E0LogArgument.num = (14477037049155648782777096073091947572881 : Int) ∧ q11EdgeS000G004082E0LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-964826873894455408233434316197969390479) (5587000647051120828450134875455859211000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 14477037049155648782777096073091947572881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14477037049155648782777096073091947572881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14477037049155648782777096073091947572881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14477037049155648782777096073091947572881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082E0LogArgument / pow2z (3 : Int)) = N3.frac (14477037049155648782777096073091947572881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20000476508644658294590283737776200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20000476508644658294590283737776199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14477037049155648782777096073091947572881 : Int) * 3 ≤ (4 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36570794887111686830029846731828957281357 rfl
  have hBridge42 : (q11EdgeS000G004082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20000476508644658294590283737776200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20000476508644658294590283737776199999999 rfl
  have hInt45 : (2 : Int) * 20000476508644658294590283737776200000000 ≤ (14477037049155648782777096073091947572881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3430158130177629759150720743723442718643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14477037049155648782777096073091947572881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G004082E0LogDown_exact : rdn (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK) = q11EdgeS000G004082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogArgument = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14477037049155648782777096073091947572881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK) = N3.frac (14477037049155648782777096073091947572881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000476508644658294590283737776200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795864566747 : Int) * 20000476508644658294590283737776200000000 ≤ (14477037049155648782777096073091947572881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4554945736641876254609578928419303942656 rfl
  have hInt18 : (14477037049155648782777096073091947572881 : Int) * 1099511627776 < ((795864566747 : Int)+1) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15445530772002782039980704809356896057343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK)) = N3.frac (795864566747) 1099511627776 := root129_rdn_cert (795864566747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082E0LogDown = N3.frac (795864566747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795864566747 : Int) * 1099511627776 = (795864566747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK)) = q11EdgeS000G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082E0LogUp_exact : rup (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK) = q11EdgeS000G004082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogArgument = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000476508644658294590283737776200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14477037049155648782777096073091947572881 : Int) * 1 * (20000476508644658294590283737776200000000 : Int) = (14477037049155648782777096073091947572881 : Int) * 2500059563580582286823785467222025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK) = N3.frac (14477037049155648782777096073091947572881) (20000476508644658294590283737776200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000476508644658294590283737776200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795864566748 : Int)-1) * 20000476508644658294590283737776200000000 < (14477037049155648782777096073091947572881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4554945736641876254609578928419303942655 rfl
  have hInt18 : (14477037049155648782777096073091947572881 : Int) * 1099511627776 ≤ (795864566748 : Int) * 20000476508644658294590283737776200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15445530772002782039980704809356896057344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK)) = N3.frac (795864566748) 1099511627776 := root129_rup_cert (795864566748 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082E0LogUp = N3.frac (198966141687) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795864566748 : Int) * 274877906944 = (198966141687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082E0LogArgument / pow2z q11EdgeS000G004082E0LogK)) = q11EdgeS000G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082E0LogY_exact : logCoordinate q11EdgeS000G004082E0LogDown = q11EdgeS000G004082E0LogY := by
  have hBridge1 : q11EdgeS000G004082E0LogDown = N3.frac (795864566747) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795864566747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303647061029 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082E0LogDown - (1 : Rat)) = N3.frac (-303647061029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795864566747 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895376194523 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082E0LogDown + (1 : Rat)) = N3.frac (1895376194523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303647061029 : Int) * 1099511627776 * (1895376194523 : Int) = (-303647061029 : Int) * 1099511627776 * (1895376194523 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082E0LogDown - (1 : Rat)) / (q11EdgeS000G004082E0LogDown + (1 : Rat))) = N3.frac (-303647061029) (1895376194523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082E0LogDown = ((q11EdgeS000G004082E0LogDown - (1 : Rat)) / (q11EdgeS000G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082E0LogDown = N3.frac (-303647061029) (1895376194523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt23 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303647061029 : Int) * 1895376194523 = (-303647061029 : Int) * 1895376194523 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082E0LogDown = q11EdgeS000G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082E0LogH0 : Rat := ((33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004 : Rat) / 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695)
def q11EdgeS000G004082E0LogH1 : Rat := ((3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149 : Rat) / 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455)
def q11EdgeS000G004082E0LogH2 : Rat := ((519534142418380230280356256476913395919160222558290466762798337909216550304 : Rat) / 2549970872269070952480569337046082899594786183991144549290669655756213678895)
def q11EdgeS000G004082E0LogH3 : Rat := ((20693728554832551815231283814933897738749833680705 : Rat) / 141962739641050043272339441698581407511072324764251)
def q11EdgeS000G004082E0LogH4 : Rat := ((4482974882828147082446932 : Rat) / 39516960106409380487172819)
def q11EdgeS000G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082E0LogP1 : Rat := ((92201537671549250538841 : Rat) / 3592450918764489135197529)
def q11EdgeS000G004082E0LogP2 : Rat := ((8501123548998115592736832696513039128849623281 : Rat) / 12905703603731822115667221972598309773733847705841)
def q11EdgeS000G004082E0LogP3 : Rat := ((783816663153444215821778703111775797045793017600583291366549108357321 : Rat) / 46363106768528562772373987946292416356268839708929900896193993741022066889)
def q11EdgeS000G004082E0LogP4 : Rat := ((72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961 : Rat) / 166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281)
def q11EdgeS000G004082E0LogP5 : Rat := ((6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201 : Rat) / 598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649)
def q11EdgeS000G004082E0LogP6 : Rat := ((614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041 : Rat) / 2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321)
theorem q11EdgeS000G004082E0LogH6_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 6 0 = q11EdgeS000G004082E0LogH6 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082E0LogH5_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 5 1 = q11EdgeS000G004082E0LogH5 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592450918764489135197529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH6)) = q11EdgeS000G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 5 0 q11EdgeS000G004082E0LogH6 q11EdgeS000G004082E0LogH5 q11EdgeS000G004082E0LogH6_exact hBridge32
theorem q11EdgeS000G004082E0LogH4_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 4 2 = q11EdgeS000G004082E0LogH4 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH4 = N3.frac (4482974882828147082446932) (39516960106409380487172819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (1 : Int) * (39516960106409380487172819 : Int) = (92201537671549250538841 : Int) * 3592450918764489135197529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH5) = N3.frac (92201537671549250538841) (39516960106409380487172819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39516960106409380487172819 + (92201537671549250538841 : Int) * 9) * (39516960106409380487172819 : Int) = (4482974882828147082446932 : Int) * 9 * 39516960106409380487172819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH5)) = N3.frac (4482974882828147082446932) (39516960106409380487172819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4482974882828147082446932 : Int) * 39516960106409380487172819 = (4482974882828147082446932 : Int) * 39516960106409380487172819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH5)) = q11EdgeS000G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 4 1 q11EdgeS000G004082E0LogH5 q11EdgeS000G004082E0LogH4 q11EdgeS000G004082E0LogH5_exact hBridge32
theorem q11EdgeS000G004082E0LogH3_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 3 3 = q11EdgeS000G004082E0LogH3 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH3 = N3.frac (20693728554832551815231283814933897738749833680705) (141962739641050043272339441698581407511072324764251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH4 = N3.frac (4482974882828147082446932) (39516960106409380487172819) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39516960106409380487172819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (4482974882828147082446932 : Int) * (141962739641050043272339441698581407511072324764251 : Int) = (413337177539688490611363572279410951453787285812 : Int) * 3592450918764489135197529 * 39516960106409380487172819 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH4) = N3.frac (413337177539688490611363572279410951453787285812) (141962739641050043272339441698581407511072324764251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141962739641050043272339441698581407511072324764251 + (413337177539688490611363572279410951453787285812 : Int) * 7) * (141962739641050043272339441698581407511072324764251 : Int) = (20693728554832551815231283814933897738749833680705 : Int) * 7 * 141962739641050043272339441698581407511072324764251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH4)) = N3.frac (20693728554832551815231283814933897738749833680705) (141962739641050043272339441698581407511072324764251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20693728554832551815231283814933897738749833680705 : Int) * 141962739641050043272339441698581407511072324764251 = (20693728554832551815231283814933897738749833680705 : Int) * 141962739641050043272339441698581407511072324764251 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH4)) = q11EdgeS000G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 3 2 q11EdgeS000G004082E0LogH4 q11EdgeS000G004082E0LogH3 q11EdgeS000G004082E0LogH4_exact hBridge32
theorem q11EdgeS000G004082E0LogH2_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 2 4 = q11EdgeS000G004082E0LogH2 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH2 = N3.frac (519534142418380230280356256476913395919160222558290466762798337909216550304) (2549970872269070952480569337046082899594786183991144549290669655756213678895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH3 = N3.frac (20693728554832551815231283814933897738749833680705) (141962739641050043272339441698581407511072324764251) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141962739641050043272339441698581407511072324764251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509994174453814190496113867409216579918957236798228909858133931151242735779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (20693728554832551815231283814933897738749833680705 : Int) * (509994174453814190496113867409216579918957236798228909858133931151242735779 : Int) = (1907993592913207956848477813539363200040597152012311380932881351594762905 : Int) * 3592450918764489135197529 * 141962739641050043272339441698581407511072324764251 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH3) = N3.frac (1907993592913207956848477813539363200040597152012311380932881351594762905) (509994174453814190496113867409216579918957236798228909858133931151242735779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509994174453814190496113867409216579918957236798228909858133931151242735779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2549970872269070952480569337046082899594786183991144549290669655756213678895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509994174453814190496113867409216579918957236798228909858133931151242735779 + (1907993592913207956848477813539363200040597152012311380932881351594762905 : Int) * 5) * (2549970872269070952480569337046082899594786183991144549290669655756213678895 : Int) = (519534142418380230280356256476913395919160222558290466762798337909216550304 : Int) * 5 * 509994174453814190496113867409216579918957236798228909858133931151242735779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH3)) = N3.frac (519534142418380230280356256476913395919160222558290466762798337909216550304) (2549970872269070952480569337046082899594786183991144549290669655756213678895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2549970872269070952480569337046082899594786183991144549290669655756213678895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2549970872269070952480569337046082899594786183991144549290669655756213678895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (519534142418380230280356256476913395919160222558290466762798337909216550304 : Int) * 2549970872269070952480569337046082899594786183991144549290669655756213678895 = (519534142418380230280356256476913395919160222558290466762798337909216550304 : Int) * 2549970872269070952480569337046082899594786183991144549290669655756213678895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH3)) = q11EdgeS000G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 2 3 q11EdgeS000G004082E0LogH3 q11EdgeS000G004082E0LogH2 q11EdgeS000G004082E0LogH3_exact hBridge32
theorem q11EdgeS000G004082E0LogH1_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 1 5 = q11EdgeS000G004082E0LogH1 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH1 = N3.frac (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149) (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH2 = N3.frac (519534142418380230280356256476913395919160222558290466762798337909216550304) (2549970872269070952480569337046082899594786183991144549290669655756213678895) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2549970872269070952480569337046082899594786183991144549290669655756213678895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (519534142418380230280356256476913395919160222558290466762798337909216550304 : Int) * (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) = (47901846803844318252665514449200575554012379209878052387306678896514077528980578889578627182357664 : Int) * 3592450918764489135197529 * 2549970872269070952480569337046082899594786183991144549290669655756213678895 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH2) = N3.frac (47901846803844318252665514449200575554012379209878052387306678896514077528980578889578627182357664) (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 + (47901846803844318252665514449200575554012379209878052387306678896514077528980578889578627182357664 : Int) * 3) * (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) = (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149 : Int) * 3 * 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH2)) = N3.frac (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149) (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149 : Int) * 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 = (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149 : Int) * 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH2)) = q11EdgeS000G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 1 4 q11EdgeS000G004082E0LogH2 q11EdgeS000G004082E0LogH1 q11EdgeS000G004082E0LogH2_exact hBridge32
theorem q11EdgeS000G004082E0LogH0_exact : hsum (q11EdgeS000G004082E0LogY ^ 2) 0 6 = q11EdgeS000G004082E0LogH0 := by
  have hBridge1 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt2 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge6 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge8 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E0LogH0 = N3.frac (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004) (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E0LogH1 = N3.frac (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149) (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455) := rfl
  have hInt19 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92201537671549250538841 : Int) * (3101450247772414222641274323841795840191282114649741315505093984876823915971364654988070439716841149 : Int) * (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) = (285958481856424007003253187160865564668304598038128838897930035796538417642541460235020442445832163520087762787550651568309 : Int) * 3592450918764489135197529 * 9160645202905709713165826428177785793911809206319589789353361917940929515327152228295475437603450455 := rfl
  have hBridge23 : ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH1) = N3.frac (285958481856424007003253187160865564668304598038128838897930035796538417642541460235020442445832163520087762787550651568309) (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 + (285958481856424007003253187160865564668304598038128838897930035796538417642541460235020442445832163520087762787550651568309 : Int) * 1) * (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) = (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004 : Int) * 1 * 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH1)) = N3.frac (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004) (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004 : Int) * 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 = (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004 : Int) * 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082E0LogY ^ 2) * q11EdgeS000G004082E0LogH1)) = q11EdgeS000G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 0 5 q11EdgeS000G004082E0LogH1 q11EdgeS000G004082E0LogH0 q11EdgeS000G004082E0LogH1_exact hBridge32
theorem q11EdgeS000G004082E0LogP0_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082E0LogP0 := by
  have hBridge1 : q11EdgeS000G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082E0LogP1_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082E0LogP1 := by
  have hBridge1 : q11EdgeS000G004082E0LogP1 = N3.frac (92201537671549250538841) (3592450918764489135197529) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92201537671549250538841 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP0 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92201537671549250538841 : Int) * 3592450918764489135197529 = (92201537671549250538841 : Int) * 3592450918764489135197529 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP0 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 0 q11EdgeS000G004082E0LogP0 q11EdgeS000G004082E0LogP1 q11EdgeS000G004082E0LogP0_exact hBridge19
theorem q11EdgeS000G004082E0LogP2_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082E0LogP2 := by
  have hBridge1 : q11EdgeS000G004082E0LogP2 = N3.frac (8501123548998115592736832696513039128849623281) (12905703603731822115667221972598309773733847705841) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP1 = N3.frac (92201537671549250538841) (3592450918764489135197529) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12905703603731822115667221972598309773733847705841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92201537671549250538841 : Int) * (92201537671549250538841 : Int) * (12905703603731822115667221972598309773733847705841 : Int) = (8501123548998115592736832696513039128849623281 : Int) * 3592450918764489135197529 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP1 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (8501123548998115592736832696513039128849623281) (12905703603731822115667221972598309773733847705841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12905703603731822115667221972598309773733847705841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12905703603731822115667221972598309773733847705841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8501123548998115592736832696513039128849623281 : Int) * 12905703603731822115667221972598309773733847705841 = (8501123548998115592736832696513039128849623281 : Int) * 12905703603731822115667221972598309773733847705841 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP1 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 1 q11EdgeS000G004082E0LogP1 q11EdgeS000G004082E0LogP2 q11EdgeS000G004082E0LogP1_exact hBridge19
theorem q11EdgeS000G004082E0LogP3_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082E0LogP3 := by
  have hBridge1 : q11EdgeS000G004082E0LogP3 = N3.frac (783816663153444215821778703111775797045793017600583291366549108357321) (46363106768528562772373987946292416356268839708929900896193993741022066889) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP2 = N3.frac (8501123548998115592736832696513039128849623281) (12905703603731822115667221972598309773733847705841) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (12905703603731822115667221972598309773733847705841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46363106768528562772373987946292416356268839708929900896193993741022066889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8501123548998115592736832696513039128849623281 : Int) * (92201537671549250538841 : Int) * (46363106768528562772373987946292416356268839708929900896193993741022066889 : Int) = (783816663153444215821778703111775797045793017600583291366549108357321 : Int) * 12905703603731822115667221972598309773733847705841 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP2 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (783816663153444215821778703111775797045793017600583291366549108357321) (46363106768528562772373987946292416356268839708929900896193993741022066889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46363106768528562772373987946292416356268839708929900896193993741022066889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46363106768528562772373987946292416356268839708929900896193993741022066889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783816663153444215821778703111775797045793017600583291366549108357321 : Int) * 46363106768528562772373987946292416356268839708929900896193993741022066889 = (783816663153444215821778703111775797045793017600583291366549108357321 : Int) * 46363106768528562772373987946292416356268839708929900896193993741022066889 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP2 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 2 q11EdgeS000G004082E0LogP2 q11EdgeS000G004082E0LogP3 q11EdgeS000G004082E0LogP2_exact hBridge19
theorem q11EdgeS000G004082E0LogP4_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082E0LogP4 := by
  have hBridge1 : q11EdgeS000G004082E0LogP4 = N3.frac (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961) (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP3 = N3.frac (783816663153444215821778703111775797045793017600583291366549108357321) (46363106768528562772373987946292416356268839708929900896193993741022066889) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (46363106768528562772373987946292416356268839708929900896193993741022066889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783816663153444215821778703111775797045793017600583291366549108357321 : Int) * (92201537671549250538841 : Int) * (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 : Int) = (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961 : Int) * 46363106768528562772373987946292416356268839708929900896193993741022066889 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP3 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961) (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961 : Int) * 166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 = (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961 : Int) * 166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP3 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 3 q11EdgeS000G004082E0LogP3 q11EdgeS000G004082E0LogP4 q11EdgeS000G004082E0LogP3_exact hBridge19
theorem q11EdgeS000G004082E0LogP5_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082E0LogP5 := by
  have hBridge1 : q11EdgeS000G004082E0LogP5 = N3.frac (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201) (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP4 = N3.frac (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961) (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72269101595330316243078367142991067725330936444348730441375322453177971511147337655617204961 : Int) * (92201537671549250538841 : Int) * (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 : Int) = (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201 : Int) * 166557185507376540239378662330505196252941985569447087079152034871653263915039131423554098865517281 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP4 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201) (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201 : Int) * 598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 = (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201 : Int) * 598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP4 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 4 q11EdgeS000G004082E0LogP4 q11EdgeS000G004082E0LogP5 q11EdgeS000G004082E0LogP4_exact hBridge19
theorem q11EdgeS000G004082E0LogP6_exact : (q11EdgeS000G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082E0LogP6 := by
  have hBridge1 : q11EdgeS000G004082E0LogP6 = N3.frac (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041) (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321) := rfl
  have hBridge2 : q11EdgeS000G004082E0LogP5 = N3.frac (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201) (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649) := rfl
  have hBridge3 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hInt4 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge8 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge10 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge9.trans hBridge8
  have hInt11 : (598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6663322293230868193767323410065553302383490891159914205878596915020700529570944176131115570212859905346259588390201 : Int) * (92201537671549250538841 : Int) * (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 : Int) = (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041 : Int) * 598348514102802306464088516901817278802100825647602161393742129833196709465456463734967345933108270931680963074048697998649 * 3592450918764489135197529 := rfl
  have hBridge15 : (q11EdgeS000G004082E0LogP5 * (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041) (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041 : Int) * 2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 = (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041 : Int) * 2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 := rfl
  have hBridge19 : (q11EdgeS000G004082E0LogP5 * (q11EdgeS000G004082E0LogY ^ 2)) = q11EdgeS000G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0LogY ^ 2) 5 q11EdgeS000G004082E0LogP5 q11EdgeS000G004082E0LogP6 q11EdgeS000G004082E0LogP5_exact hBridge19
def q11EdgeS000G004082E0LogPositive : QI := ⟨((1931016400435 : Rat) / 1099511627776), ((482754100161 : Rat) / 274877906944)⟩
theorem q11EdgeS000G004082E0LogPositive_exact : logPos q11EdgeS000G004082E0LogArgument q11EdgeS000G004082E0LogK = q11EdgeS000G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082E0LogArgument q11EdgeS000G004082E0LogK q11EdgeS000G004082E0LogDown q11EdgeS000G004082E0LogUp q11EdgeS000G004082E0LogY q11EdgeS000G004082E0LogH0 q11EdgeS000G004082E0LogP6 q11EdgeS000G004082E0LogPositive
    q11EdgeS000G004082E0LogDown_exact q11EdgeS000G004082E0LogUp_exact q11EdgeS000G004082E0LogY_exact q11EdgeS000G004082E0LogH0_exact q11EdgeS000G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0LogDown = N3.frac (795864566747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082E0LogUp = N3.frac (198966141687) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G004082E0LogY = N3.frac (-303647061029) (1895376194523) := rfl
  have hBridge7 : q11EdgeS000G004082E0LogH0 = N3.frac (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004) (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695) := rfl
  have hBridge8 : q11EdgeS000G004082E0LogP6 = N3.frac (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041) (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795864566747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795864566746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895376194523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895376194522 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303647061029 : Int) * 1 < (0 : Int) * 1895376194523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303647061028 rfl
  have hBridge16 : q11EdgeS000G004082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082E0LogY) = N3.frac (303647061029) (1895376194523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303647061029) (1895376194523))
  have hInt18 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303647061029 : Int) * (33195126757510550862528121616760815898783850008656247715553747176622357438242646965658224468766787064762540731860229041494004 : Int) * (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) = (-10079602680403197121865485133793305614513853190458025828366890501469485411135917121691724552423409696222198981000261292460448005925570116 : Int) * 1895376194523 * 32909168275654126855524868429599950334115545410618118876655817140825819020600105505423204026320954901242452969072678389925695 := rfl
  have hBridge22 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0) = N3.frac (-10079602680403197121865485133793305614513853190458025828366890501469485411135917121691724552423409696222198981000261292460448005925570116) (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10079602680403197121865485133793305614513853190458025828366890501469485411135917121691724552423409696222198981000261292460448005925570116 : Int) * (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) = (-20159205360806394243730970267586611229027706380916051656733781002938970822271834243383449104846819392444397962000522584920896011851140232 : Int) * 1 * 62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) = N3.frac (-20159205360806394243730970267586611229027706380916051656733781002938970822271834243383449104846819392444397962000522584920896011851140232) (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4074182527488956766199958065524008762417283929199596360278211925999293283032133200480358916290123963791390986309823671605448085126581391313420586597834172615883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303647061029 : Int) * (614368561436999835427701898964240244169926708244233129920035701273983655587449218975127246425512794089034506009983149084369051767014297041 : Int) * (4074182527488956766199958065524008762417283929199596360278211925999293283032133200480358916290123963791390986309823671605448085126581391313420586597834172615883 : Int) = (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 1895376194523 * 2149537669229979030322609946564140374744117163480857290844354438951920228380941098301631787762324579872662065859217714307261801845699170445590138321 := rfl
  have hBridge32 : ((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) = N3.frac (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189) (4074182527488956766199958065524008762417283929199596360278211925999293283032133200480358916290123963791390986309823671605448085126581391313420586597834172615883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895376194523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303647061029 : Int) * (-303647061029 : Int) * (3592450918764489135197529 : Int) = (92201537671549250538841 : Int) * 1895376194523 * 1895376194523 := rfl
  have hBridge37 : (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) = N3.frac (92201537671549250538841) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082E0LogY ^ 2) = (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogY) := pow_two q11EdgeS000G004082E0LogY
  have hBridge39 : (q11EdgeS000G004082E0LogY ^ 2) = N3.frac (92201537671549250538841) (3592450918764489135197529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592450918764489135197529 - (92201537671549250538841 : Int) * 1) * (3592450918764489135197529 : Int) = (3500249381092939884658688 : Int) * 1 * 3592450918764489135197529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2)) = N3.frac (3500249381092939884658688) (3592450918764489135197529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4074182527488956766199958065524008762417283929199596360278211925999293283032133200480358916290123963791390986309823671605448085126581391313420586597834172615883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592450918764489135197529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3969617175787998130591858621886017865002726470320854872816480279594325944523653717911588651522342960585709135218190969833629858298992233199278731897384548171776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500249381092939884658688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 3592450918764489135197529 * (3969617175787998130591858621886017865002726470320854872816480279594325944523653717911588651522342960585709135218190969833629858298992233199278731897384548171776 : Int) = (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 4074182527488956766199958065524008762417283929199596360278211925999293283032133200480358916290123963791390986309823671605448085126581391313420586597834172615883 * (3500249381092939884658688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))) = N3.frac (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189) (3969617175787998130591858621886017865002726470320854872816480279594325944523653717911588651522342960585709135218190969833629858298992233199278731897384548171776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3969617175787998130591858621886017865002726470320854872816480279594325944523653717911588651522342960585709135218190969833629858298992233199278731897384548171776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * (1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 : Int) = (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 1 * 3969617175787998130591858621886017865002726470320854872816480279594325944523653717911588651522342960585709135218190969833629858298992233199278731897384548171776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2)))) = N3.frac (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189) (1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G004082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G004082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198966141687 : Int) * 1099511627776 - (795864566747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795864566747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795864566747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795864566747 : Int) = (1 : Int) * 1099511627776 * (795864566747 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) / q11EdgeS000G004082E0LogDown) = N3.frac (1) (795864566747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20159205360806394243730970267586611229027706380916051656733781002938970822271834243383449104846819392444397962000522584920896011851140232 : Int) * 1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 - (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485) * (109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840 : Int) = (-35281123054004345110545500822082262832652507933477688947108475881434486886302637632847446430688316210388674601658568058112745521042291174320199351191831833903203 : Int) * 62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 * 1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) = N3.frac (-35281123054004345110545500822082262832652507933477688947108475881434486886302637632847446430688316210388674601658568058112745521042291174320199351191831833903203) (109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35281123054004345110545500822082262832652507933477688947108475881434486886302637632847446430688316210388674601658568058112745521042291174320199351191831833903203 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840) * (10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000 : Int) = (18283845481226712238819075827565079576160291602373690885675615538381298495749486074570846966879217317886194084369936236423718954747386143498456439405513885057506097377556605709 : Int) * 109164472334169948591276112101865491287574977933823509002453207688843963474400477242568687916864431416107001218500251670424821103222286412980165127178075074723840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogK : Rat) * L2.lo)) = N3.frac (18283845481226712238819075827565079576160291602373690885675615538381298495749486074570846966879217317886194084369936236423718954747386143498456439405513885057506097377556605709) (10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20159205360806394243730970267586611229027706380916051656733781002938970822271834243383449104846819392444397962000522584920896011851140232 : Int) * 1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 + (186551208068959624966778354832013849310083596624693734638132766474600128118110709840578847828408405489373371106100220553283014931857450542724061115189 : Int) * 62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485) * (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) = (-11760374344494570740986647358578881267043661503122831106130721690413294191365541179951756116074880983087916665942499078813907086727053177271959930497395037077471 : Int) * 62375254131226356827985021341885416995545724841353967593628734312829395236849738916641333986030023028928425793094775778908422529835968485 * 1984808587893999065295929310943008932501363235160427436408240139797162972261826858955794325761171480292854567609095484916814929149496116599639365948692274085888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) = N3.frac (-11760374344494570740986647358578881267043661503122831106130721690413294191365541179951756116074880983087916665942499078813907086727053177271959930497395037077471) (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795864566747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11760374344494570740986647358578881267043661503122831106130721690413294191365541179951756116074880983087916665942499078813907086727053177271959930497395037077471 : Int) * 795864566747 + (1 : Int) * 36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280) * (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) = (-11760374344448849196184803118374179918479819813356398429289551756900849735798270731180389237745176364484087371899469839226731846262180285309149038740584512651231 : Int) * 36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 * 795864566747 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) / q11EdgeS000G004082E0LogDown)) = N3.frac (-11760374344448849196184803118374179918479819813356398429289551756900849735798270731180389237745176364484087371899469839226731846262180285309149038740584512651231) (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11760374344448849196184803118374179918479819813356398429289551756900849735798270731180389237745176364484087371899469839226731846262180285309149038740584512651231 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280) * (3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000 : Int) = (6094615161065597777291555323079778090779158786208472031735880786014254656496216969924444036461493502676088238774415792628073573202870775904795369858439967809328894011790662737 : Int) * 36388157444723316197092037367288497095858325977941169667484402562947987824800159080856229305621477138702333739500083890141607034407428804326721709059358358241280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) / q11EdgeS000G004082E0LogDown)) + ((q11EdgeS000G004082E0LogK : Rat) * L2.hi)) = N3.frac (6094615161065597777291555323079778090779158786208472031735880786014254656496216969924444036461493502676088238774415792628073573202870775904795369858439967809328894011790662737) (3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931016400435 : Int) * 10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000 ≤ (18283845481226712238819075827565079576160291602373690885675615538381298495749486074570846966879217317886194084369936236423718954747386143498456439405513885057506097377556605709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3339310703937030927026630813010397229039876053896321281673248411364971123780544347010715091929487055498008112130078854471937281585419073770745439342573454642428392684004573184 rfl
  have hInt115 : (18283845481226712238819075827565079576160291602373690885675615538381298495749486074570846966879217317886194084369936236423718954747386143498456439405513885057506097377556605709 : Int) * 1099511627776 < ((1931016400435 : Int)+1) * 10410735352913851603629695139109181526906488221533156299825020569691082332077071880585545341192668096171093103265786330263597593614796296403900635450179584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7071424648976820676603064326098784297866612167636835018151772158326111208296527533574830249263181040673084991135707475791660312029377222633155196107606129357571607315995426815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogK : Rat) * L2.lo))) = N3.frac (1931016400435) 1099511627776 := root129_rdn_cert (1931016400435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931016400644 : Int)-1) * 3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000 < (6094615161065597777291555323079778090779158786208472031735880786014254656496216969924444036461493502676088238774415792628073573202870775904795369858439967809328894011790662737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344475591376381233536092274563125163972834505271096869511758069397318416004272927211513654752400096686924737693139883977079454759286446432539616797895549053730522516697382911 rfl
  have hInt119 : (6094615161065597777291555323079778090779158786208472031735880786014254656496216969924444036461493502676088238774415792628073573202870775904795369858439967809328894011790662737 : Int) * 1099511627776 ≤ (1931016400644 : Int) * 3470245117637950534543231713036393842302162740511052099941673523230360777359023960195181780397556032057031034421928776754532531204932098801300211816726528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2125769526261569301007139438473268678329328235239955230429915453833042361354751032983668125645155935370106296728788892777453076445645652368760595018830978946269477483302617088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) / q11EdgeS000G004082E0LogDown)) + ((q11EdgeS000G004082E0LogK : Rat) * L2.hi))) = N3.frac (1931016400644) 1099511627776 := root129_rup_cert (1931016400644 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082E0LogPositive.lo = N3.frac (1931016400435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G004082E0LogPositive.hi = N3.frac (482754100161) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931016400435 : Int) * 1099511627776 = (1931016400435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogK : Rat) * L2.lo))) = q11EdgeS000G004082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931016400644 : Int) * 274877906944 = (482754100161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082E0LogY * q11EdgeS000G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082E0LogY) * q11EdgeS000G004082E0LogP6) / ((1 : Rat) - (q11EdgeS000G004082E0LogY ^ 2))))) + ((q11EdgeS000G004082E0LogUp - q11EdgeS000G004082E0LogDown) / q11EdgeS000G004082E0LogDown)) + ((q11EdgeS000G004082E0LogK : Rat) * L2.hi))) = q11EdgeS000G004082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082E0LogValue : QI := ⟨((1931016400435 : Rat) / 1099511627776), ((482754100161 : Rat) / 274877906944)⟩
theorem q11EdgeS000G004082E0LogValue_exact : logI q11EdgeS000G004082E0LogArgument = q11EdgeS000G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082E0LogArgument q11EdgeS000G004082E0LogK q11EdgeS000G004082E0LogPositive q11EdgeS000G004082E0LogValue q11EdgeS000G004082E0LogK_exact q11EdgeS000G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0LogArgument = N3.frac (14477037049155648782777096073091947572881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (14477037049155648782777096073091947572881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14477037049155648782777096073091947572880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082E0LogPositive.lo = N3.frac (1931016400435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082E0LogPositive.hi = N3.frac (482754100161) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G004082E0LogValue.lo = N3.frac (1931016400435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082E0LogValue.hi = N3.frac (482754100161) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1931016400435 : Int) * 1099511627776 = (1931016400435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082E0LogPositive.lo = q11EdgeS000G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482754100161 : Int) * 274877906944 = (482754100161 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G004082E0LogPositive.hi = q11EdgeS000G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082E0AtanMagnitude : Rat := ((120319910536034841641 : Rat) / 395193315000000000)
def q11EdgeS000G004082E0AtanReduced : Rat := ((395193315000000000 : Rat) / 120319910536034841641)
def q11EdgeS000G004082E0AtanRatio : Rat := ((395193315000000000 : Rat) / 120319910536034841641)
def q11EdgeS000G004082E0AtanDown : Rat := ((451421177 : Rat) / 137438953472)
def q11EdgeS000G004082E0AtanUp : Rat := ((3611369417 : Rat) / 1099511627776)
def q11EdgeS000G004082E0AtanIndex : Nat := 0
theorem q11EdgeS000G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082E0AtanArgument = q11EdgeS000G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082E0AtanArgument = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (120319910536034841641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120319910536034841641 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082E0AtanMagnitude = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120319910536034841641 : Int) * 395193315000000000 = (120319910536034841641 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082E0AtanArgument = q11EdgeS000G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082E0AtanMagnitude = q11EdgeS000G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G004082E0AtanMagnitude = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (120319910536034841641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119924717221034841640 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (120319910536034841641 : Int) = (395193315000000000 : Int) * 1 * (120319910536034841641 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082E0AtanMagnitude) = N3.frac (395193315000000000) (120319910536034841641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082E0AtanReduced = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hInt14 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 120319910536034841641 = (395193315000000000 : Int) * 120319910536034841641 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082E0AtanMagnitude) = q11EdgeS000G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082E0AtanIndex_exact : atIdx q11EdgeS000G004082E0AtanReduced = q11EdgeS000G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G004082E0AtanReduced = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (120319910536034841641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120319910536034841640 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 120319910536034841641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117158364016034841640 rfl
  have hBridge13 : q11EdgeS000G004082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082E0AtanIndex]
theorem q11EdgeS000G004082E0AtanRatio_exact : (q11EdgeS000G004082E0AtanReduced - (q11EdgeS000G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082E0AtanReduced * ((q11EdgeS000G004082E0AtanIndex : Rat) / 4)) = q11EdgeS000G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G004082E0AtanReduced = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 120319910536034841641) * (120319910536034841641 : Int) = (395193315000000000 : Int) * 120319910536034841641 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082E0AtanReduced - ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (120319910536034841641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 120319910536034841641 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082E0AtanReduced * ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082E0AtanReduced * ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (120319910536034841641 : Int) = (395193315000000000 : Int) * 120319910536034841641 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082E0AtanReduced - ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082E0AtanReduced * ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (120319910536034841641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082E0AtanRatio = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hInt35 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (120319910536034841641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 120319910536034841641 = (395193315000000000 : Int) * 120319910536034841641 := rfl
  have hBridge38 : ((q11EdgeS000G004082E0AtanReduced - ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082E0AtanReduced * ((q11EdgeS000G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082E0AtanDown_exact : rdn q11EdgeS000G004082E0AtanRatio = q11EdgeS000G004082E0AtanDown := by
  have hBridge1 : q11EdgeS000G004082E0AtanRatio = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hInt2 : 0 < (120319910536034841641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3611369416 : Int) * 120319910536034841641 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16151124427289348344 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((3611369416 : Int)+1) * 120319910536034841641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168786108745493296 rfl
  have hBridge5 : (rdn q11EdgeS000G004082E0AtanRatio) = N3.frac (3611369416) 1099511627776 := root129_rdn_cert (3611369416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3611369416 : Int) * 137438953472 = (451421177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082E0AtanRatio) = q11EdgeS000G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082E0AtanUp_exact : rup q11EdgeS000G004082E0AtanRatio = q11EdgeS000G004082E0AtanUp := by
  have hBridge1 : q11EdgeS000G004082E0AtanRatio = N3.frac (395193315000000000) (120319910536034841641) := rfl
  have hInt2 : 0 < (120319910536034841641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3611369417 : Int)-1) * 120319910536034841641 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16151124427289348343 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (3611369417 : Int) * 120319910536034841641 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104168786108745493297 rfl
  have hBridge5 : (rup q11EdgeS000G004082E0AtanRatio) = N3.frac (3611369417) 1099511627776 := root129_rup_cert (3611369417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082E0AtanUp = N3.frac (3611369417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3611369417 : Int) * 1099511627776 = (3611369417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082E0AtanRatio) = q11EdgeS000G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082E0AtanH0 : Rat := ((8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G004082E0AtanH1 : Rat := ((147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G004082E0AtanH2 : Rat := ((4670774768184079756710636261631590615538236197237143797634087469186197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G004082E0AtanH3 : Rat := ((35324083999775934554486662766437754797145145055 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G004082E0AtanH4 : Rat := ((207782291216552992814663 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082E0AtanP1 : Rat := ((203781079044065329 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G004082E0AtanP2 : Rat := ((41526728176363601582161735219878241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G004082E0AtanP3 : Rat := ((8462361476948965966124057682961967593276861029606289 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G004082E0AtanP4 : Rat := ((1724469153033590655109720023999289128735688682831303586962710865254081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G004082E0AtanP5 : Rat := ((351414184783390527521352130147216377842145116819313295778369596944892200342694747857649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G004082E0AtanP6 : Rat := ((71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G004082E0AtanH6_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 6 0 = q11EdgeS000G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082E0AtanH5_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 5 1 = q11EdgeS000G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-203781079044065329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH6)) = q11EdgeS000G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 5 0 q11EdgeS000G004082E0AtanH6 q11EdgeS000G004082E0AtanH5 q11EdgeS000G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb5b9ccf33b5e942 : q11EdgeS000G004082E0AtanH4 = N3.frac (207782291216552992814663) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanH4_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 4 2 = q11EdgeS000G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH4 = N3.frac (207782291216552992814663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cb5b9ccf33b5e942
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-203781079044065329 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-203781079044065329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH5) = N3.frac (-203781079044065329) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-203781079044065329 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207782291216552992814663 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH5)) = N3.frac (207782291216552992814663) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207782291216552992814663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207782291216552992814663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH5)) = q11EdgeS000G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 4 1 q11EdgeS000G004082E0AtanH5 q11EdgeS000G004082E0AtanH4 q11EdgeS000G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f6387a064a5e951 : q11EdgeS000G004082E0AtanH3 = N3.frac (35324083999775934554486662766437754797145145055) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanH3_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 3 3 = q11EdgeS000G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH3 = N3.frac (35324083999775934554486662766437754797145145055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f6387a064a5e951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH4 = N3.frac (207782291216552992814663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cb5b9ccf33b5e942
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-203781079044065329 : Int) * (207782291216552992814663 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-42342099510357386559282491035689761119127 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH4) = N3.frac (-42342099510357386559282491035689761119127) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-42342099510357386559282491035689761119127 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324083999775934554486662766437754797145145055 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH4)) = N3.frac (35324083999775934554486662766437754797145145055) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324083999775934554486662766437754797145145055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324083999775934554486662766437754797145145055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH4)) = q11EdgeS000G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 3 2 q11EdgeS000G004082E0AtanH4 q11EdgeS000G004082E0AtanH3 q11EdgeS000G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_146afb3cdcb6091d : q11EdgeS000G004082E0AtanH2 = N3.frac (4670774768184079756710636261631590615538236197237143797634087469186197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanH2_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 2 4 = q11EdgeS000G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH2 = N3.frac (4670774768184079756710636261631590615538236197237143797634087469186197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_146afb3cdcb6091d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH3 = N3.frac (35324083999775934554486662766437754797145145055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f6387a064a5e951
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-203781079044065329 : Int) * (35324083999775934554486662766437754797145145055 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7198379953717543084820438912079733879814793602076943422601298095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH3) = N3.frac (-7198379953717543084820438912079733879814793602076943422601298095) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7198379953717543084820438912079733879814793602076943422601298095 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670774768184079756710636261631590615538236197237143797634087469186197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH3)) = N3.frac (4670774768184079756710636261631590615538236197237143797634087469186197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670774768184079756710636261631590615538236197237143797634087469186197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670774768184079756710636261631590615538236197237143797634087469186197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH3)) = q11EdgeS000G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 2 3 q11EdgeS000G004082E0AtanH3 q11EdgeS000G004082E0AtanH2 q11EdgeS000G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c033a46c13c0381 : q11EdgeS000G004082E0AtanH1 = N3.frac (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanH1_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 1 5 = q11EdgeS000G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH1 = N3.frac (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1c033a46c13c0381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH2 = N3.frac (4670774768184079756710636261631590615538236197237143797634087469186197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_146afb3cdcb6091d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-203781079044065329 : Int) * (4670774768184079756710636261631590615538236197237143797634087469186197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-951815522232345870289481155213505980788782055296846872070995624114197962511030133063813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH2) = N3.frac (-951815522232345870289481155213505980788782055296846872070995624114197962511030133063813) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-951815522232345870289481155213505980788782055296846872070995624114197962511030133063813 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH2)) = N3.frac (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH2)) = q11EdgeS000G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 1 4 q11EdgeS000G004082E0AtanH2 q11EdgeS000G004082E0AtanH1 q11EdgeS000G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a48cd4a67f968b8 : q11EdgeS000G004082E0AtanH0 = N3.frac (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanH0_exact : hsum (-q11EdgeS000G004082E0AtanDown ^ 2) 0 6 = q11EdgeS000G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge8 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (-203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E0AtanH0 = N3.frac (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2a48cd4a67f968b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E0AtanH1 = N3.frac (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1c033a46c13c0381
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-203781079044065329 : Int) * (147047582726123482006633133650896772494922085885704476245924317692145285878703357447480934267 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-29965515078750904762030133261778822833260482107746421388444150954193496149330536039614468156185181682702728843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH1) = N3.frac (-29965515078750904762030133261778822833260482107746421388444150954193496149330536039614468156185181682702728843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-29965515078750904762030133261778822833260482107746421388444150954193496149330536039614468156185181682702728843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH1)) = N3.frac (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082E0AtanDown ^ 2)) * q11EdgeS000G004082E0AtanH1)) = q11EdgeS000G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E0AtanDown ^ 2) 0 5 q11EdgeS000G004082E0AtanH1 q11EdgeS000G004082E0AtanH0 q11EdgeS000G004082E0AtanH1_exact hBridge33
theorem q11EdgeS000G004082E0AtanP0_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fd0ac36561ce8c3 : q11EdgeS000G004082E0AtanP1 = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP1_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP1 = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4fd0ac36561ce8c3
  have hBridge2 : q11EdgeS000G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP0 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203781079044065329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (203781079044065329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP0 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 0 q11EdgeS000G004082E0AtanP0 q11EdgeS000G004082E0AtanP1 q11EdgeS000G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a172dd3bda33f5b1 : q11EdgeS000G004082E0AtanP2 = N3.frac (41526728176363601582161735219878241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP2_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP2 = N3.frac (41526728176363601582161735219878241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a172dd3bda33f5b1
  have hBridge2 : q11EdgeS000G004082E0AtanP1 = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4fd0ac36561ce8c3
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203781079044065329 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (41526728176363601582161735219878241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP1 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (41526728176363601582161735219878241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41526728176363601582161735219878241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (41526728176363601582161735219878241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP1 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 1 q11EdgeS000G004082E0AtanP1 q11EdgeS000G004082E0AtanP2 q11EdgeS000G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35c49e05c097357b : q11EdgeS000G004082E0AtanP3 = N3.frac (8462361476948965966124057682961967593276861029606289) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP3_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP3 = N3.frac (8462361476948965966124057682961967593276861029606289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_35c49e05c097357b
  have hBridge2 : q11EdgeS000G004082E0AtanP2 = N3.frac (41526728176363601582161735219878241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a172dd3bda33f5b1
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41526728176363601582161735219878241 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (8462361476948965966124057682961967593276861029606289 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP2 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (8462361476948965966124057682961967593276861029606289) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8462361476948965966124057682961967593276861029606289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (8462361476948965966124057682961967593276861029606289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP2 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 2 q11EdgeS000G004082E0AtanP2 q11EdgeS000G004082E0AtanP3 q11EdgeS000G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12735a279a8fd0ec : q11EdgeS000G004082E0AtanP4 = N3.frac (1724469153033590655109720023999289128735688682831303586962710865254081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP4_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP4 = N3.frac (1724469153033590655109720023999289128735688682831303586962710865254081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_12735a279a8fd0ec
  have hBridge2 : q11EdgeS000G004082E0AtanP3 = N3.frac (8462361476948965966124057682961967593276861029606289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_35c49e05c097357b
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8462361476948965966124057682961967593276861029606289 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1724469153033590655109720023999289128735688682831303586962710865254081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP3 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (1724469153033590655109720023999289128735688682831303586962710865254081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1724469153033590655109720023999289128735688682831303586962710865254081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1724469153033590655109720023999289128735688682831303586962710865254081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP3 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 3 q11EdgeS000G004082E0AtanP3 q11EdgeS000G004082E0AtanP4 q11EdgeS000G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5398ece54ae39707 : q11EdgeS000G004082E0AtanP5 = N3.frac (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP5_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP5 = N3.frac (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5398ece54ae39707
  have hBridge2 : q11EdgeS000G004082E0AtanP4 = N3.frac (1724469153033590655109720023999289128735688682831303586962710865254081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_12735a279a8fd0ec
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1724469153033590655109720023999289128735688682831303586962710865254081 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP4 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP4 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 4 q11EdgeS000G004082E0AtanP4 q11EdgeS000G004082E0AtanP5 q11EdgeS000G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c7dd33c3e9bf3b75 : q11EdgeS000G004082E0AtanP6 = N3.frac (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanP6_exact : (q11EdgeS000G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G004082E0AtanP6 = N3.frac (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c7dd33c3e9bf3b75
  have hBridge2 : q11EdgeS000G004082E0AtanP5 = N3.frac (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5398ece54ae39707
  have hBridge3 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (451421177 : Int) * (451421177 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (203781079044065329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E0AtanDown ^ 2) = (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanDown) := pow_two q11EdgeS000G004082E0AtanDown
  have hBridge10 : (q11EdgeS000G004082E0AtanDown ^ 2) = N3.frac (203781079044065329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351414184783390527521352130147216377842145116819313295778369596944892200342694747857649 : Int) * (203781079044065329 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E0AtanP5 * (q11EdgeS000G004082E0AtanDown ^ 2)) = N3.frac (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E0AtanP5 * (q11EdgeS000G004082E0AtanDown ^ 2)) = q11EdgeS000G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E0AtanDown ^ 2) 5 q11EdgeS000G004082E0AtanP5 q11EdgeS000G004082E0AtanP6 q11EdgeS000G004082E0AtanP5_exact hBridge19
def q11EdgeS000G004082E0AtanSeries : QI := ⟨((923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Rat) / (45045 * 2 ^ 481)), ((923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G004082E0AtanShifted : QI := ⟨((923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Rat) / (45045 * 2 ^ 481)), ((923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G004082E0AtanPositive : QI := ⟨((8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G004082E0AtanValue : QI := ⟨((430874367437 : Rat) / 274877906944), ((861748734875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_23750cc44a62b364 : q11EdgeS000G004082E0AtanSeries.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_880c1d8def9ecc5d : q11EdgeS000G004082E0AtanSeries.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanSeries_exact : atser q11EdgeS000G004082E0AtanRatio = q11EdgeS000G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082E0AtanRatio q11EdgeS000G004082E0AtanDown q11EdgeS000G004082E0AtanUp q11EdgeS000G004082E0AtanH0 q11EdgeS000G004082E0AtanP6 q11EdgeS000G004082E0AtanSeries
    q11EdgeS000G004082E0AtanDown_exact q11EdgeS000G004082E0AtanUp_exact q11EdgeS000G004082E0AtanH0_exact q11EdgeS000G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0AtanDown = N3.frac (451421177) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G004082E0AtanUp = N3.frac (3611369417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082E0AtanH0 = N3.frac (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2a48cd4a67f968b8
  have hBridge7 : q11EdgeS000G004082E0AtanP6 = N3.frac (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c7dd33c3e9bf3b75
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (451421177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451421177 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (451421177 : Int) * (8332974884979725354963577444170792288230468532252436486027393089400768581054499764224118623640744736168107701715317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (3761681330488987240874400921978230843775521352090857339640229842658961177564242184712274120871525013957561648571093319068109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) = N3.frac (3761681330488987240874400921978230843775521352090857339640229842658961177564242184712274120871525013957561648571093319068109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (451421177 : Int) * (71611561766549884644427229951060118462931931703823146091148775258773403497492575163699408434190348351521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) = N3.frac (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat)) = N3.frac (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((3761681330488987240874400921978230843775521352090857339640229842658961177564242184712274120871525013957561648571093319068109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) - ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat))) = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((3761681330488987240874400921978230843775521352090857339640229842658961177564242184712274120871525013957561648571093319068109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (32326975499464148155401566635357211074296163480623460008309329409423969383134014829158154629565934094883619560217 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (923729967385559681408894570142437987841785237493345549235177456171353103474069855425180596356793368139287957979020056069411185761696613011724436833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) + ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat))) = N3.frac (923729967385559681408894570142437987841785237493345549235177456171353103474069855425180596356793368139287957979020056069411185761696613011724436833) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3611369417 : Int) * 137438953472 - (451421177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G004082E0AtanUp - q11EdgeS000G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((923729967385559681408894570142437987841785237493345549235177456171353103474069855425180596356793368139287957979020056069411185761696613011724436833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) + ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G004082E0AtanUp - q11EdgeS000G004082E0AtanDown)) = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082E0AtanSeries.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23750cc44a62b364
  have hBridge52 : q11EdgeS000G004082E0AtanSeries.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_880c1d8def9ecc5d
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) - ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat))) = q11EdgeS000G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanH0) + ((q11EdgeS000G004082E0AtanDown * q11EdgeS000G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G004082E0AtanUp - q11EdgeS000G004082E0AtanDown)) = q11EdgeS000G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_251e52d814de09b1 : q11EdgeS000G004082E0AtanShifted.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a30113b4611bca9 : q11EdgeS000G004082E0AtanShifted.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanShifted_exact : atanS q11EdgeS000G004082E0AtanReduced = q11EdgeS000G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082E0AtanReduced q11EdgeS000G004082E0AtanRatio q11EdgeS000G004082E0AtanIndex q11EdgeS000G004082E0AtanSeries q11EdgeS000G004082E0AtanShifted
    q11EdgeS000G004082E0AtanIndex_exact q11EdgeS000G004082E0AtanRatio_exact q11EdgeS000G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0AtanSeries.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23750cc44a62b364
  have hBridge5 : q11EdgeS000G004082E0AtanSeries.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_880c1d8def9ecc5d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082E0AtanSeries.lo) = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082E0AtanSeries.hi) = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082E0AtanShifted.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_251e52d814de09b1
  have hBridge17 : q11EdgeS000G004082E0AtanShifted.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a30113b4611bca9
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082E0AtanSeries.lo) = q11EdgeS000G004082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082E0AtanSeries.hi) = q11EdgeS000G004082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_42d1484531bd7e21 : q11EdgeS000G004082E0AtanPositive.lo = N3.frac (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dcc9117e91d8182 : q11EdgeS000G004082E0AtanPositive.hi = N3.frac (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E0AtanPositive_exact : atanP q11EdgeS000G004082E0AtanMagnitude = q11EdgeS000G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082E0AtanMagnitude q11EdgeS000G004082E0AtanReduced q11EdgeS000G004082E0AtanShifted q11EdgeS000G004082E0AtanPositive
    q11EdgeS000G004082E0AtanReduced_exact q11EdgeS000G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0AtanMagnitude = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (120319910536034841641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119924717221034841640 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082E0AtanShifted.lo = N3.frac (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_251e52d814de09b1
  have hBridge24 : q11EdgeS000G004082E0AtanShifted.hi = N3.frac (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a30113b4611bca9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (923729967641344449658079041898643385703622458196156292142679346994632213021662798652274420233576773447112018999993085645616341894634629655169336673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082E0AtanShifted.hi) = N3.frac (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (923729967385559681408894570142213961901573950946628616378394430698608231061149134847323012703986060031462839256253990057828293838419069528172133023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082E0AtanShifted.lo) = N3.frac (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082E0AtanPositive.lo = N3.frac (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42d1484531bd7e21
  have hBridge46 : q11EdgeS000G004082E0AtanPositive.hi = N3.frac (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0dcc9117e91d8182
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082E0AtanShifted.hi) = q11EdgeS000G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082E0AtanShifted.lo) = q11EdgeS000G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082E0AtanValue_exact : atanI q11EdgeS000G004082E0AtanArgument = q11EdgeS000G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082E0AtanArgument q11EdgeS000G004082E0AtanMagnitude q11EdgeS000G004082E0AtanPositive q11EdgeS000G004082E0AtanValue
    q11EdgeS000G004082E0AtanMagnitude_exact q11EdgeS000G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0AtanArgument = N3.frac (120319910536034841641) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (120319910536034841641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120319910536034841641 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082E0AtanPositive.lo = N3.frac (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42d1484531bd7e21
  have hBridge10 : q11EdgeS000G004082E0AtanPositive.hi = N3.frac (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0dcc9117e91d8182
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723497469748 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1693425457176782566441108129236717424157315148792302238089073695154138615663394991444825022884264630724007104508790372391213891787266957649738297393967892858404864 rfl
  have hInt13 : (8408439652969908787814614746237021922784717292523292387660437168860846206667568002765847480105128925623638817115026997970392522036056716510152484210285751666919139 : Int) * 1099511627776 < ((1723497469748 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3670769925856354566683588496130759086556094402307231815349140616305397745082467677863615697196873821458549204709187583553818383011070628242818502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G004082E0AtanPositive.lo) = N3.frac (1723497469748) 1099511627776 := root129_rdn_cert (1723497469748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723497469750 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1693425486666758552982148400671203202917361002856712785253222930314125700854416235981059605957061526284940664964359359323256040225492032269111003411404597911093247 rfl
  have hInt17 : (8408439652974787495121579164767414915270295619309521701285558112877483250369980053323331155247053862623891370365696268562066031427457114257387815636805820944038173 : Int) * 1099511627776 ≤ (1723497469750 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3670769896366378580142548224696273307796048548242821268184991381145410659891446433327381114124076925897615644253618596621776234572845553623445796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G004082E0AtanPositive.hi) = N3.frac (1723497469750) 1099511627776 := root129_rup_cert (1723497469750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082E0AtanValue.lo = N3.frac (430874367437) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G004082E0AtanValue.hi = N3.frac (861748734875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723497469748 : Int) * 274877906944 = (430874367437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082E0AtanPositive.lo) = q11EdgeS000G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723497469750 : Int) * 549755813888 = (861748734875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082E0AtanPositive.hi) = q11EdgeS000G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082E0 : EV := ⟨⟨((-308839635641 : Rat) / 1099511627776), ((-308839635389 : Rat) / 1099511627776)⟩, ⟨((1931016400435 : Rat) / 2199023255552), ((482754100161 : Rat) / 549755813888)⟩, ⟨((430874367437 : Rat) / 274877906944), ((861748734875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082E0AtU_exact : edge q11EdgeS000G004082E0U q11EdgeS000G004082Y = q11EdgeS000G004082E0 := by
  refine q11Edge082_exact q11EdgeS000G004082E0U q11EdgeS000G004082Y q11EdgeS000G004082E0LogArgument q11EdgeS000G004082E0AtanArgument q11EdgeS000G004082E0LogValue q11EdgeS000G004082E0AtanValue q11EdgeS000G004082E0
    q11EdgeS000G004082E0LogArgument_exact q11EdgeS000G004082E0AtanArgument_exact q11EdgeS000G004082E0LogValue_exact q11EdgeS000G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E0U = N3.frac (120319910536034841641) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (120319910536034841641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120319910536034841641 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082E0LogValue.lo = N3.frac (1931016400435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082E0LogValue.hi = N3.frac (482754100161) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1931016400435 : Int) * (2199023255552 : Int) = (1931016400435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) = N3.frac (1931016400435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482754100161 : Int) * (549755813888 : Int) = (482754100161 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) = N3.frac (482754100161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082E0AtanValue.lo = N3.frac (430874367437) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G004082E0AtanValue.hi = N3.frac (861748734875) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1931016400435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268006855117 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268006855117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120319910536034841641 : Int) * (-268006855117 : Int) * (109952472586787197904842915840000 : Int) = (-32246560830721491611343525526997 : Int) * 50000595632258045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-32246560830721491611343525526997) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (430874367437 : Int) * (42950184604213749181579264 : Int) = (532120842549862761421875 : Int) * 10000119126451609 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.lo) = N3.frac (532120842549862761421875) (42950184604213749181579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109952472586787197904842915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32246560830721491611343525526997 : Int) * 42950184604213749181579264 + (532120842549862761421875 : Int) * 109952472586787197904842915840000) * (109952472586787197904842915840000 : Int) = (-30884331473793842942103525526997 : Int) * 109952472586787197904842915840000 * 42950184604213749181579264 := rfl
  have hBridge57 : ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.lo)) = N3.frac (-30884331473793842942103525526997) (109952472586787197904842915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482754100161 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67001713727 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67001713727) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120319910536034841641 : Int) * (-67001713727 : Int) * (27488118146696799476210728960000 : Int) = (-8061640201393657577328060906007 : Int) * 50000595632258045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-8061640201393657577328060906007) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (861748734875 : Int) * (85900369208427498363158528 : Int) = (1064241685100960501953125 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.hi) = N3.frac (1064241685100960501953125) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1616948126276282322130042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8061640201393657577328060906007 : Int) * 85900369208427498363158528 + (1064241685100960501953125 : Int) * 27488118146696799476210728960000) * (1616948126276282322130042880000 : Int) = (-454181344833020600982532994471 : Int) * 27488118146696799476210728960000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.hi)) = N3.frac (-454181344833020600982532994471) (1616948126276282322130042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109952472586787197904842915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-308839635641 : Int) * 109952472586787197904842915840000 ≤ (-30884331473793842942103525526997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781612216308439668787750371328 rfl
  have hInt80 : (-30884331473793842942103525526997 : Int) * 1099511627776 < ((-308839635641 : Int)+1) * 109952472586787197904842915840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104170860370478758236055165468671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.lo))) = N3.frac (-308839635641) 1099511627776 := root129_rdn_cert (-308839635641 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1616948126276282322130042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-308839635389 : Int)-1) * 1616948126276282322130042880000 < (-454181344833020600982532994471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863462870098333529828705173503 rfl
  have hInt84 : (-454181344833020600982532994471 : Int) * 1099511627776 ≤ (-308839635389 : Int) * 1616948126276282322130042880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753485256177948792301337706496 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.hi))) = N3.frac (-308839635389) 1099511627776 := root129_rup_cert (-308839635389 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082E0.g.lo = N3.frac (-308839635641) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-308839635641 : Int) * 1099511627776 = (-308839635641 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.lo))) = q11EdgeS000G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082E0.g.hi = N3.frac (-308839635389) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-308839635389 : Int) * 1099511627776 = (-308839635389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E0AtanValue.hi))) = q11EdgeS000G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082E0.l.lo = N3.frac (1931016400435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1931016400435 : Int) * 2199023255552 = (1931016400435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.lo) = q11EdgeS000G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082E0.l.hi = N3.frac (482754100161) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482754100161 : Int) * 549755813888 = (482754100161 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E0LogValue.hi) = q11EdgeS000G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082E0.a.lo = N3.frac (430874367437) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430874367437 : Int) * 274877906944 = (430874367437 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G004082E0AtanValue.lo = q11EdgeS000G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082E0.a.hi = N3.frac (861748734875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861748734875 : Int) * 549755813888 = (861748734875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082E0AtanValue.hi = q11EdgeS000G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082E0_exact : edge (q11EdgeS000G004082X) q11EdgeS000G004082Y = q11EdgeS000G004082E0 := by
  rw [q11EdgeS000G004082E0U_exact]
  exact q11EdgeS000G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
