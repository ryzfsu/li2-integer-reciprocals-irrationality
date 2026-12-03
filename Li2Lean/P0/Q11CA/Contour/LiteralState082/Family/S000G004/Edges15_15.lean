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
def q11EdgeS000G004082E2U : Rat := ((20318719271518751641 : Rat) / 50000595632258045000)
def q11EdgeS000G004082E2LogArgument : Rat := ((413006530591008198595968250687040192881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082E2AtanArgument : Rat := ((20318719271518751641 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082E2U_exact : q11EdgeS000G004082X - 2 = q11EdgeS000G004082E2U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 1 - (2 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (20318719271518751641 : Int) * 50000595632258045000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082X - (2 : Rat)) = N3.frac (20318719271518751641) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082E2U = N3.frac (20318719271518751641) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20318719271518751641 : Int) * 50000595632258045000 = (20318719271518751641 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - (2 : Rat)) = q11EdgeS000G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082E2LogArgument_exact : q11EdgeS000G004082E2U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082E2LogArgument := by
  have hBridge1 : q11EdgeS000G004082E2U = N3.frac (20318719271518751641) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20318719271518751641 : Int) * (20318719271518751641 : Int) * (2500059563580582286823785467222025000000 : Int) = (412850352834787509370968250687040192881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082E2U * q11EdgeS000G004082E2U) = N3.frac (412850352834787509370968250687040192881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2U ^ 2) = (q11EdgeS000G004082E2U * q11EdgeS000G004082E2U) := pow_two q11EdgeS000G004082E2U
  have hBridge8 : (q11EdgeS000G004082E2U ^ 2) = N3.frac (412850352834787509370968250687040192881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((412850352834787509370968250687040192881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082E2U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082E2LogArgument = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 = (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082E2U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082E2AtanArgument_exact : q11EdgeS000G004082E2U / q11EdgeS000G004082Y = q11EdgeS000G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G004082E2U = N3.frac (20318719271518751641) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20318719271518751641 : Int) * 10000119126451609 * (395193315000000000 : Int) = (20318719271518751641 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082E2U / q11EdgeS000G004082Y) = N3.frac (20318719271518751641) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082E2AtanArgument = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20318719271518751641 : Int) * 395193315000000000 = (20318719271518751641 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082E2U / q11EdgeS000G004082Y) = q11EdgeS000G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082E2LogK : Int := -3
def q11EdgeS000G004082E2LogDown : Rat := ((1453102923937 : Rat) / 1099511627776)
def q11EdgeS000G004082E2LogUp : Rat := ((726551461969 : Rat) / 549755813888)
def q11EdgeS000G004082E2LogY : Rat := ((353591296161 : Rat) / 2552614551713)
theorem q11EdgeS000G004082E2LogK_exact : logRed q11EdgeS000G004082E2LogArgument = q11EdgeS000G004082E2LogK := by
  have hBridge1 : q11EdgeS000G004082E2LogArgument = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-427330876686860981344239557341144810479 : Int) * 413006530591008198595968250687040192881 + (70594495173580985873282705543397938254 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082E2LogArgument.num = (413006530591008198595968250687040192881 : Int) ∧ q11EdgeS000G004082E2LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (-427330876686860981344239557341144810479) (70594495173580985873282705543397938254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 413006530591008198595968250687040192881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (413006530591008198595968250687040192881 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 413006530591008198595968250687040192881 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (413006530591008198595968250687040192881 : Int) * 4 * (625014890895145571705946366805506250000 : Int) = (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G004082E2LogArgument / pow2z (-2 : Int)) = N3.frac (413006530591008198595968250687040192881) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (413006530591008198595968250687040192881 : Int) * 3 ≤ (4 : Int) * 625014890895145571705946366805506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1261039971807557691035880715160904421357 rfl
  have hBridge43 : (q11EdgeS000G004082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt45 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt46 : (413006530591008198595968250687040192881 : Int) * 3 < (2 : Int) * 625014890895145571705946366805506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11010190017266547623987981549891921356 rfl
  have hBridge47 : (q11EdgeS000G004082E2LogArgument / pow2z (-2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (128 : Int) - 130 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 413006530591008198595968250687040192881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS000G004082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G004082E2LogDown_exact : rdn (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK) = q11EdgeS000G004082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G004082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G004082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G004082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G004082E2LogArgument = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := rfl
  have hInt11 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (312507445447572785852973183402753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (413006530591008198595968250687040192881 : Int) * 8 * (312507445447572785852973183402753125000 : Int) = (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK) = N3.frac (413006530591008198595968250687040192881) (312507445447572785852973183402753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (312507445447572785852973183402753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1453102923937 : Int) * 312507445447572785852973183402753125000 ≤ (413006530591008198595968250687040192881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287228984630447676331267788861263937656 rfl
  have hInt19 : (413006530591008198595968250687040192881 : Int) * 1099511627776 < ((1453102923937 : Int)+1) * 312507445447572785852973183402753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25278460817125109521705394541489187343 rfl
  have hBridge20 : (rdn (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK)) = N3.frac (1453102923937) 1099511627776 := root129_rdn_cert (1453102923937 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G004082E2LogDown = N3.frac (1453102923937) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453102923937 : Int) * 1099511627776 = (1453102923937 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK)) = q11EdgeS000G004082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G004082E2LogUp_exact : rup (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK) = q11EdgeS000G004082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G004082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G004082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G004082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G004082E2LogArgument = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := rfl
  have hInt18 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (312507445447572785852973183402753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (413006530591008198595968250687040192881 : Int) * 8 * (312507445447572785852973183402753125000 : Int) = (413006530591008198595968250687040192881 : Int) * 2500059563580582286823785467222025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK) = N3.frac (413006530591008198595968250687040192881) (312507445447572785852973183402753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (312507445447572785852973183402753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1453102923938 : Int)-1) * 312507445447572785852973183402753125000 < (413006530591008198595968250687040192881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287228984630447676331267788861263937655 rfl
  have hInt26 : (413006530591008198595968250687040192881 : Int) * 1099511627776 ≤ (1453102923938 : Int) * 312507445447572785852973183402753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25278460817125109521705394541489187344 rfl
  have hBridge27 : (rup (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK)) = N3.frac (1453102923938) 1099511627776 := root129_rup_cert (1453102923938 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G004082E2LogUp = N3.frac (726551461969) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453102923938 : Int) * 549755813888 = (726551461969 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G004082E2LogArgument / pow2z q11EdgeS000G004082E2LogK)) = q11EdgeS000G004082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G004082E2LogY_exact : logCoordinate q11EdgeS000G004082E2LogDown = q11EdgeS000G004082E2LogY := by
  have hBridge1 : q11EdgeS000G004082E2LogDown = N3.frac (1453102923937) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1453102923937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353591296161 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082E2LogDown - (1 : Rat)) = N3.frac (353591296161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1453102923937 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552614551713 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082E2LogDown + (1 : Rat)) = N3.frac (2552614551713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353591296161 : Int) * 1099511627776 * (2552614551713 : Int) = (353591296161 : Int) * 1099511627776 * (2552614551713 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082E2LogDown - (1 : Rat)) / (q11EdgeS000G004082E2LogDown + (1 : Rat))) = N3.frac (353591296161) (2552614551713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082E2LogDown = ((q11EdgeS000G004082E2LogDown - (1 : Rat)) / (q11EdgeS000G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082E2LogDown = N3.frac (353591296161) (2552614551713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt23 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353591296161 : Int) * 2552614551713 = (353591296161 : Int) * 2552614551713 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082E2LogDown = q11EdgeS000G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082E2LogH0 : Rat := ((4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548 : Rat) / 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865)
def q11EdgeS000G004082E2LogH1 : Rat := ((702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569 : Rat) / 2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755)
def q11EdgeS000G004082E2LogH2 : Rat := ((21597481112885694956839761314528477924233906366807545087552288663566774684768 : Rat) / 106505533873861180034461512239018094906793267921008368326858671703621202182465)
def q11EdgeS000G004082E2LogH3 : Rat := ((474097276620418779333077798444942386515267579984055 : Rat) / 3269126212958255369185967969241102327041641045768397)
def q11EdgeS000G004082E2LogH4 : Rat := ((72799492788273903583619348 : Rat) / 645068263912079035172202531)
def q11EdgeS000G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082E2LogP1 : Rat := ((125026804720816013337921 : Rat) / 6515841049616959951234369)
def q11EdgeS000G004082E2LogP2 : Rat := ((15631701898697061358898994353341904972136602241 : Rat) / 42456184583873446353064519081053276974566766828161)
def q11EdgeS000G004082E2LogP3 : Rat := ((1954381740742406390200664223659929948883880668327499352813857898880961 : Rat) / 276637750321717350738861070750696350407255241353268489160671874554860265409)
def q11EdgeS000G004082E2LogP4 : Rat := ((244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081 : Rat) / 1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921)
def q11EdgeS000G004082E2LogP5 : Rat := ((30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601 : Rat) / 11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849)
def q11EdgeS000G004082E2LogP6 : Rat := ((3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521 : Rat) / 76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281)
theorem q11EdgeS000G004082E2LogH6_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 6 0 = q11EdgeS000G004082E2LogH6 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082E2LogH5_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 5 1 = q11EdgeS000G004082E2LogH5 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6515841049616959951234369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH6)) = q11EdgeS000G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 5 0 q11EdgeS000G004082E2LogH6 q11EdgeS000G004082E2LogH5 q11EdgeS000G004082E2LogH6_exact hBridge32
theorem q11EdgeS000G004082E2LogH4_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 4 2 = q11EdgeS000G004082E2LogH4 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH4 = N3.frac (72799492788273903583619348) (645068263912079035172202531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71674251545786559463578059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (1 : Int) * (71674251545786559463578059 : Int) = (125026804720816013337921 : Int) * 6515841049616959951234369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH5) = N3.frac (125026804720816013337921) (71674251545786559463578059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71674251545786559463578059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645068263912079035172202531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71674251545786559463578059 + (125026804720816013337921 : Int) * 9) * (645068263912079035172202531 : Int) = (72799492788273903583619348 : Int) * 9 * 71674251545786559463578059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH5)) = N3.frac (72799492788273903583619348) (645068263912079035172202531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645068263912079035172202531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645068263912079035172202531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72799492788273903583619348 : Int) * 645068263912079035172202531 = (72799492788273903583619348 : Int) * 645068263912079035172202531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH5)) = q11EdgeS000G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 4 1 q11EdgeS000G004082E2LogH5 q11EdgeS000G004082E2LogH4 q11EdgeS000G004082E2LogH5_exact hBridge32
theorem q11EdgeS000G004082E2LogH3_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 3 3 = q11EdgeS000G004082E2LogH3 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH3 = N3.frac (474097276620418779333077798444942386515267579984055) (3269126212958255369185967969241102327041641045768397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH4 = N3.frac (72799492788273903583619348) (645068263912079035172202531) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645068263912079035172202531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467018030422607909883709709891586046720234435109771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (72799492788273903583619348 : Int) * (467018030422607909883709709891586046720234435109771 : Int) = (1011320885401552778481155507622334256433306410612 : Int) * 6515841049616959951234369 * 645068263912079035172202531 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH4) = N3.frac (1011320885401552778481155507622334256433306410612) (467018030422607909883709709891586046720234435109771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467018030422607909883709709891586046720234435109771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3269126212958255369185967969241102327041641045768397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467018030422607909883709709891586046720234435109771 + (1011320885401552778481155507622334256433306410612 : Int) * 7) * (3269126212958255369185967969241102327041641045768397 : Int) = (474097276620418779333077798444942386515267579984055 : Int) * 7 * 467018030422607909883709709891586046720234435109771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH4)) = N3.frac (474097276620418779333077798444942386515267579984055) (3269126212958255369185967969241102327041641045768397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3269126212958255369185967969241102327041641045768397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3269126212958255369185967969241102327041641045768397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (474097276620418779333077798444942386515267579984055 : Int) * 3269126212958255369185967969241102327041641045768397 = (474097276620418779333077798444942386515267579984055 : Int) * 3269126212958255369185967969241102327041641045768397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH4)) = q11EdgeS000G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 3 2 q11EdgeS000G004082E2LogH4 q11EdgeS000G004082E2LogH3 q11EdgeS000G004082E2LogH4_exact hBridge32
theorem q11EdgeS000G004082E2LogH2_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 2 4 = q11EdgeS000G004082E2LogH2 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH2 = N3.frac (21597481112885694956839761314528477924233906366807545087552288663566774684768) (106505533873861180034461512239018094906793267921008368326858671703621202182465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH3 = N3.frac (474097276620418779333077798444942386515267579984055) (3269126212958255369185967969241102327041641045768397) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3269126212958255369185967969241102327041641045768397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21301106774772236006892302447803618981358653584201673665371734340724240436493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (474097276620418779333077798444942386515267579984055 : Int) * (21301106774772236006892302447803618981358653584201673665371734340724240436493 : Int) = (59274867622691789989491773344971788575050556521174284436110864568506849655 : Int) * 6515841049616959951234369 * 3269126212958255369185967969241102327041641045768397 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH3) = N3.frac (59274867622691789989491773344971788575050556521174284436110864568506849655) (21301106774772236006892302447803618981358653584201673665371734340724240436493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21301106774772236006892302447803618981358653584201673665371734340724240436493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106505533873861180034461512239018094906793267921008368326858671703621202182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21301106774772236006892302447803618981358653584201673665371734340724240436493 + (59274867622691789989491773344971788575050556521174284436110864568506849655 : Int) * 5) * (106505533873861180034461512239018094906793267921008368326858671703621202182465 : Int) = (21597481112885694956839761314528477924233906366807545087552288663566774684768 : Int) * 5 * 21301106774772236006892302447803618981358653584201673665371734340724240436493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH3)) = N3.frac (21597481112885694956839761314528477924233906366807545087552288663566774684768) (106505533873861180034461512239018094906793267921008368326858671703621202182465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106505533873861180034461512239018094906793267921008368326858671703621202182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106505533873861180034461512239018094906793267921008368326858671703621202182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21597481112885694956839761314528477924233906366807545087552288663566774684768 : Int) * 106505533873861180034461512239018094906793267921008368326858671703621202182465 = (21597481112885694956839761314528477924233906366807545087552288663566774684768 : Int) * 106505533873861180034461512239018094906793267921008368326858671703621202182465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH3)) = q11EdgeS000G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 2 3 q11EdgeS000G004082E2LogH3 q11EdgeS000G004082E2LogH2 q11EdgeS000G004082E2LogH3_exact hBridge32
theorem q11EdgeS000G004082E2LogH1_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 1 5 = q11EdgeS000G004082E2LogH1 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH1 = N3.frac (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569) (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH2 = N3.frac (21597481112885694956839761314528477924233906366807545087552288663566774684768) (106505533873861180034461512239018094906793267921008368326858671703621202182465) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106505533873861180034461512239018094906793267921008368326858671703621202182465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (21597481112885694956839761314528477924233906366807545087552288663566774684768 : Int) * (693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585 : Int) = (2700264053562271891703905275949225117971824876948777300755138896196334166452708346496949658235487328 : Int) * 6515841049616959951234369 * 106505533873861180034461512239018094906793267921008368326858671703621202182465 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH2) = N3.frac (2700264053562271891703905275949225117971824876948777300755138896196334166452708346496949658235487328) (693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585 + (2700264053562271891703905275949225117971824876948777300755138896196334166452708346496949658235487328 : Int) * 3) * (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 : Int) = (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569 : Int) * 3 * 693973129626674313981131385340956526053328618360316171845542608510977279481822598455345696993517139585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH2)) = N3.frac (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569) (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569 : Int) * 2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 = (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569 : Int) * 2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH2)) = q11EdgeS000G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 1 4 q11EdgeS000G004082E2LogH2 q11EdgeS000G004082E2LogH1 q11EdgeS000G004082E2LogH2_exact hBridge32
theorem q11EdgeS000G004082E2LogH0_exact : hsum (q11EdgeS000G004082E2LogY ^ 2) 0 6 = q11EdgeS000G004082E2LogH0 := by
  have hBridge1 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt2 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge6 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge8 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082E2LogH0 = N3.frac (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548) (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082E2LogH1 = N3.frac (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569) (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755) := rfl
  have hInt19 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125026804720816013337921 : Int) * (702073921787361129656243101168804201407244092991162503747808025199566281981180723494836545968223601569 : Int) * (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) = (29259353039628618335344899526826775613846813606882003019884930243504132354995915465112730520057386292382092367198404020932683 : Int) * 6515841049616959951234369 * 2081919388880022941943394156022869578159985855080948515536627825532931838445467795366037090980551418755 := rfl
  have hBridge23 : ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH1) = N3.frac (29259353039628618335344899526826775613846813606882003019884930243504132354995915465112730520057386292382092367198404020932683) (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 + (29259353039628618335344899526826775613846813606882003019884930243504132354995915465112730520057386292382092367198404020932683 : Int) * 1) * (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) = (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548 : Int) * 1 * 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH1)) = N3.frac (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548) (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548 : Int) * 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 = (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548 : Int) * 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082E2LogY ^ 2) * q11EdgeS000G004082E2LogH1)) = q11EdgeS000G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 0 5 q11EdgeS000G004082E2LogH1 q11EdgeS000G004082E2LogH0 q11EdgeS000G004082E2LogH1_exact hBridge32
theorem q11EdgeS000G004082E2LogP0_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082E2LogP0 := by
  have hBridge1 : q11EdgeS000G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082E2LogP1_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082E2LogP1 := by
  have hBridge1 : q11EdgeS000G004082E2LogP1 = N3.frac (125026804720816013337921) (6515841049616959951234369) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125026804720816013337921 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 1 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP0 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125026804720816013337921 : Int) * 6515841049616959951234369 = (125026804720816013337921 : Int) * 6515841049616959951234369 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP0 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 0 q11EdgeS000G004082E2LogP0 q11EdgeS000G004082E2LogP1 q11EdgeS000G004082E2LogP0_exact hBridge19
theorem q11EdgeS000G004082E2LogP2_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082E2LogP2 := by
  have hBridge1 : q11EdgeS000G004082E2LogP2 = N3.frac (15631701898697061358898994353341904972136602241) (42456184583873446353064519081053276974566766828161) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP1 = N3.frac (125026804720816013337921) (6515841049616959951234369) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42456184583873446353064519081053276974566766828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125026804720816013337921 : Int) * (125026804720816013337921 : Int) * (42456184583873446353064519081053276974566766828161 : Int) = (15631701898697061358898994353341904972136602241 : Int) * 6515841049616959951234369 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP1 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (15631701898697061358898994353341904972136602241) (42456184583873446353064519081053276974566766828161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42456184583873446353064519081053276974566766828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42456184583873446353064519081053276974566766828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15631701898697061358898994353341904972136602241 : Int) * 42456184583873446353064519081053276974566766828161 = (15631701898697061358898994353341904972136602241 : Int) * 42456184583873446353064519081053276974566766828161 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP1 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 1 q11EdgeS000G004082E2LogP1 q11EdgeS000G004082E2LogP2 q11EdgeS000G004082E2LogP1_exact hBridge19
theorem q11EdgeS000G004082E2LogP3_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082E2LogP3 := by
  have hBridge1 : q11EdgeS000G004082E2LogP3 = N3.frac (1954381740742406390200664223659929948883880668327499352813857898880961) (276637750321717350738861070750696350407255241353268489160671874554860265409) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP2 = N3.frac (15631701898697061358898994353341904972136602241) (42456184583873446353064519081053276974566766828161) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (42456184583873446353064519081053276974566766828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276637750321717350738861070750696350407255241353268489160671874554860265409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15631701898697061358898994353341904972136602241 : Int) * (125026804720816013337921 : Int) * (276637750321717350738861070750696350407255241353268489160671874554860265409 : Int) = (1954381740742406390200664223659929948883880668327499352813857898880961 : Int) * 42456184583873446353064519081053276974566766828161 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP2 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (1954381740742406390200664223659929948883880668327499352813857898880961) (276637750321717350738861070750696350407255241353268489160671874554860265409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276637750321717350738861070750696350407255241353268489160671874554860265409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276637750321717350738861070750696350407255241353268489160671874554860265409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1954381740742406390200664223659929948883880668327499352813857898880961 : Int) * 276637750321717350738861070750696350407255241353268489160671874554860265409 = (1954381740742406390200664223659929948883880668327499352813857898880961 : Int) * 276637750321717350738861070750696350407255241353268489160671874554860265409 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP2 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 2 q11EdgeS000G004082E2LogP2 q11EdgeS000G004082E2LogP3 q11EdgeS000G004082E2LogP2_exact hBridge19
theorem q11EdgeS000G004082E2LogP4_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082E2LogP4 := by
  have hBridge1 : q11EdgeS000G004082E2LogP4 = N3.frac (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081) (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP3 = N3.frac (1954381740742406390200664223659929948883880668327499352813857898880961) (276637750321717350738861070750696350407255241353268489160671874554860265409) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (276637750321717350738861070750696350407255241353268489160671874554860265409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1954381740742406390200664223659929948883880668327499352813857898880961 : Int) * (125026804720816013337921 : Int) * (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 : Int) = (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081 : Int) * 276637750321717350738861070750696350407255241353268489160671874554860265409 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP3 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081) (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081 : Int) * 1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 = (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081 : Int) * 1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP3 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 3 q11EdgeS000G004082E2LogP3 q11EdgeS000G004082E2LogP4 q11EdgeS000G004082E2LogP3_exact hBridge19
theorem q11EdgeS000G004082E2LogP5_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082E2LogP5 := by
  have hBridge1 : q11EdgeS000G004082E2LogP5 = N3.frac (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601) (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP4 = N3.frac (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081) (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244350104249729313138333632984921989806124595815531120962778361084504020900787144676246222081 : Int) * (125026804720816013337921 : Int) * (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 : Int) = (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601 : Int) * 1802527609419933283067873728158328639099554852883938108689721061067473453199539216767131680502641921 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP4 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601) (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601 : Int) * 11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 = (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601 : Int) * 11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP4 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 4 q11EdgeS000G004082E2LogP4 q11EdgeS000G004082E2LogP5 q11EdgeS000G004082E2LogP4_exact hBridge19
theorem q11EdgeS000G004082E2LogP6_exact : (q11EdgeS000G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082E2LogP6 := by
  have hBridge1 : q11EdgeS000G004082E2LogP6 = N3.frac (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521) (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281) := rfl
  have hBridge2 : q11EdgeS000G004082E2LogP5 = N3.frac (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601) (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849) := rfl
  have hBridge3 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hInt4 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge8 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge10 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge9.trans hBridge8
  have hInt11 : (11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30550312767541941890796335421588722591795935240582827470776637079144223224844188767367421297862529446880782664833601 : Int) * (125026804720816013337921 : Int) * (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 : Int) = (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521 : Int) * 11744983390526327710661314061119669766495270163263817332350118329603077955710695681237696871959617928507968628778429555382849 * 6515841049616959951234369 := rfl
  have hBridge15 : (q11EdgeS000G004082E2LogP5 * (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521) (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521 : Int) * 76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 = (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521 : Int) * 76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 := rfl
  have hBridge19 : (q11EdgeS000G004082E2LogP5 * (q11EdgeS000G004082E2LogY ^ 2)) = q11EdgeS000G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2LogY ^ 2) 5 q11EdgeS000G004082E2LogP5 q11EdgeS000G004082E2LogP6 q11EdgeS000G004082E2LogP5_exact hBridge19
def q11EdgeS000G004082E2LogPositive : QI := ⟨((-989893853755 : Rat) / 549755813888), ((-989893853739 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082E2LogPositive_exact : logPos q11EdgeS000G004082E2LogArgument q11EdgeS000G004082E2LogK = q11EdgeS000G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082E2LogArgument q11EdgeS000G004082E2LogK q11EdgeS000G004082E2LogDown q11EdgeS000G004082E2LogUp q11EdgeS000G004082E2LogY q11EdgeS000G004082E2LogH0 q11EdgeS000G004082E2LogP6 q11EdgeS000G004082E2LogPositive
    q11EdgeS000G004082E2LogDown_exact q11EdgeS000G004082E2LogUp_exact q11EdgeS000G004082E2LogY_exact q11EdgeS000G004082E2LogH0_exact q11EdgeS000G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2LogDown = N3.frac (1453102923937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082E2LogUp = N3.frac (726551461969) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082E2LogY = N3.frac (353591296161) (2552614551713) := rfl
  have hBridge7 : q11EdgeS000G004082E2LogH0 = N3.frac (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548) (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865) := rfl
  have hBridge8 : q11EdgeS000G004082E2LogP6 = N3.frac (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521) (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1453102923937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453102923936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552614551713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552614551712 rfl
  have hInt15 : (0 : Int) * 2552614551713 ≤ (353591296161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353591296161 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353591296161 : Int) * (4551077958392264786939950813057899635714525826463451675974680487140689145303613752741626026224510288767950014446893782843329548 : Int) * (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) = (1609221554237678533690415712862728536132548914354721632801875056465911167650688052709216913951456370192939845363135848175865358870190265228 : Int) * 2552614551713 * 4521818605352636168604605913531072860100679012856569672954795556897185012948617837276513295704452902475567922079695378822396865 := rfl
  have hBridge21 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0) = N3.frac (1609221554237678533690415712862728536132548914354721632801875056465911167650688052709216913951456370192939845363135848175865358870190265228) (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1609221554237678533690415712862728536132548914354721632801875056465911167650688052709216913951456370192939845363135848175865358870190265228 : Int) * (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) = (3218443108475357067380831425725457072265097828709443265603750112931822335301376105418433827902912740385879690726271696351730717740380530456 : Int) * 1 * 11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) = N3.frac (3218443108475357067380831425725457072265097828709443265603750112931822335301376105418433827902912740385879690726271696351730717740380530456) (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195347622079519635697456163936380586082517323901888394966917968960083123681297687282148132907805995709827807944960459949759380211968830546499770197038432317112353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353591296161 : Int) * (3819607988547318585886153437395267027374888009701097292619990058058376479553858734892333928469026326573512295993453184845476540136048283521 : Int) * (195347622079519635697456163936380586082517323901888394966917968960083123681297687282148132907805995709827807944960459949759380211968830546499770197038432317112353 : Int) = (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 2552614551713 * 76528444903060828192220782116558250565818110173602971995727313366368704544408436595950799159607656686521626244334035545325547612672727061745921937281 := rfl
  have hBridge31 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) = N3.frac (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881) (195347622079519635697456163936380586082517323901888394966917968960083123681297687282148132907805995709827807944960459949759380211968830546499770197038432317112353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552614551713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353591296161 : Int) * (353591296161 : Int) * (6515841049616959951234369 : Int) = (125026804720816013337921 : Int) * 2552614551713 * 2552614551713 := rfl
  have hBridge36 : (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) = N3.frac (125026804720816013337921) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082E2LogY ^ 2) = (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogY) := pow_two q11EdgeS000G004082E2LogY
  have hBridge38 : (q11EdgeS000G004082E2LogY ^ 2) = N3.frac (125026804720816013337921) (6515841049616959951234369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6515841049616959951234369 - (125026804720816013337921 : Int) * 1) * (6515841049616959951234369 : Int) = (6390814244896143937896448 : Int) * 1 * 6515841049616959951234369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2)) = N3.frac (6390814244896143937896448) (6515841049616959951234369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195347622079519635697456163936380586082517323901888394966917968960083123681297687282148132907805995709827807944960459949759380211968830546499770197038432317112353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6515841049616959951234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191599266523816256720194743810711154018304436294926241934144504111092303706459709633277071757322820035694092529021284374648073100799196445737789570330283240062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6390814244896143937896448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 6515841049616959951234369 * (191599266523816256720194743810711154018304436294926241934144504111092303706459709633277071757322820035694092529021284374648073100799196445737789570330283240062976 : Int) = (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 195347622079519635697456163936380586082517323901888394966917968960083123681297687282148132907805995709827807944960459949759380211968830546499770197038432317112353 * (6390814244896143937896448 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))) = N3.frac (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881) (191599266523816256720194743810711154018304436294926241934144504111092303706459709633277071757322820035694092529021284374648073100799196445737789570330283240062976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191599266523816256720194743810711154018304436294926241934144504111092303706459709633277071757322820035694092529021284374648073100799196445737789570330283240062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * (95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 : Int) = (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 1 * 191599266523816256720194743810711154018304436294926241934144504111092303706459709633277071757322820035694092529021284374648073100799196445737789570330283240062976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2)))) = N3.frac (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881) (95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G004082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G004082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G004082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G004082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726551461969 : Int) * 1099511627776 - (1453102923937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453102923937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1453102923937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1453102923937 : Int) = (1 : Int) * 1099511627776 * (1453102923937 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) / q11EdgeS000G004082E2LogDown) = N3.frac (1) (1453102923937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3218443108475357067380831425725457072265097828709443265603750112931822335301376105418433827902912740385879690726271696351730717740380530456 : Int) * 95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 - (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745) * (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) = (1469176575928013617351093731463955055531222100851613360263320431851412217441531769445259925120405875477489197831955541132367786871730414938535108302635806696700137 : Int) * 11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 * 95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) = N3.frac (1469176575928013617351093731463955055531222100851613360263320431851412217441531769445259925120405875477489197831955541132367786871730414938535108302635806696700137) (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1469176575928013617351093731463955055531222100851613360263320431851412217441531769445259925120405875477489197831955541132367786871730414938535108302635806696700137 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840) * (502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000 : Int) = (-904785057412125435160549976765565463936473750185287262226417557957836123120570253068969720472692128682290911093173591912081066273060708711561383495335639676232561497204458263911 : Int) * 5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogK : Rat) * L2.hi)) = N3.frac (-904785057412125435160549976765565463936473750185287262226417557957836123120570253068969720472692128682290911093173591912081066273060708711561383495335639676232561497204458263911) (502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3218443108475357067380831425725457072265097828709443265603750112931822335301376105418433827902912740385879690726271696351730717740380530456 : Int) * 95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 + (1350580139497356422264490594711118035896192120612428533881470184247794982408765025079672030549800077154760690590596198799785572324423051850669606862881 : Int) * 11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745) * (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) = (1469176576076577432695802937913049020949445084800194493530687570578373937708789217510224077879169798837967206318979217097333368739706827894221644006209463451617047 : Int) * 11542459972229722235805436008715148389681835522449779959296456480582672107059458221002542567138306254190593519354544534072330287396151579745 * 95799633261908128360097371905355577009152218147463120967072252055546151853229854816638535878661410017847046264510642187324036550399598222868894785165141620031488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) = N3.frac (1469176576076577432695802937913049020949445084800194493530687570578373937708789217510224077879169798837967206318979217097333368739706827894221644006209463451617047) (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453102923937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1469176576076577432695802937913049020949445084800194493530687570578373937708789217510224077879169798837967206318979217097333368739706827894221644006209463451617047 : Int) * 1453102923937 + (1 : Int) * 5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840) * (752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120 : Int) = (209882368011457636056649628912137565321609371188935885203895296080757871504876590172700281192917774149449558816003916756835912751448769346864987858846391057210481 : Int) * 5268979829404947059805355454794556735503371998110471653188973863055038351927642014915119473326377550981587544548085320302822010271977902257789213184082789101731840 * 1453102923937 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) / q11EdgeS000G004082E2LogDown)) = N3.frac (209882368011457636056649628912137565321609371188935885203895296080757871504876590172700281192917774149449558816003916756835912751448769346864987858846391057210481) (752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((209882368011457636056649628912137565321609371188935885203895296080757871504876590172700281192917774149449558816003916756835912751448769346864987858846391057210481 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120) * (71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000 : Int) = (-129255008199658783066992458806175136242281497231995122860402017536486699353907168980566743821524684710342075778474874691412718588438767440372380118505556551809389201646183176287 : Int) * 752711404200706722829336493542079533643338856872924521884139123293576907418234573559302781903768221568798220649726474328974572895996843179684173312011827014533120 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) / q11EdgeS000G004082E2LogDown)) + ((q11EdgeS000G004082E2LogK : Rat) * L2.lo)) = N3.frac (-129255008199658783066992458806175136242281497231995122860402017536486699353907168980566743821524684710342075778474874691412718588438767440372380118505556551809389201646183176287) (71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979787707510 : Int) * 502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000 ≤ (-904785057412125435160549976765565463936473750185287262226417557957836123120570253068969720472692128682290911093173591912081066273060708711561383495335639676232561497204458263911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23862968450057532552980186208999787672092588175869263199035986023789487511857609905210812844897509764955191311662175777054180842401644955796025210941572914702420762961394008064 rfl
  have hInt114 : (-904785057412125435160549976765565463936473750185287262226417557957836123120570253068969720472692128682290911093173591912081066273060708711561383495335639676232561497204458263911 : Int) * 1099511627776 < ((-1979787707510 : Int)+1) * 502489073696608262997184319953399346876465987978980222052476297669891200249447061053764293034208064172896151022728473692209435488889494157580300634773520384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478626105246550730444204133744399559204373399803110958853440311646101712737589451148553480189310554407940959711066297915155254646487849201784275423831947469297579237038605991935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogK : Rat) * L2.hi))) = N3.frac (-1979787707510) 1099511627776 := root129_rdn_cert (-1979787707510 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979787707478 : Int)-1) * 71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000 < (-129255008199658783066992458806175136242281497231995122860402017536486699353907168980566743821524684710342075778474874691412718588438767440372380118505556551809389201646183176287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57851790396405994526625850501141599331465049602612684540081559098931120153472942558253415559831644916429024555187659922174256247893568249089505135470479665688037023214666252287 rfl
  have hInt118 : (-129255008199658783066992458806175136242281497231995122860402017536486699353907168980566743821524684710342075778474874691412718588438767440372380118505556551809389201646183176287 : Int) * 1099511627776 ≤ (-1979787707478 : Int) * 71784153385229751856740617136199906696637998282711460293210899667127314321349580150537756147744009167556593003246924813172776498412784879654328662110502912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13932362988823757330114766635058307365172948680098775753129340568196194167876637592284340587912364251127568448059264890998520250519216630564823526640023246311962976785333747712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) / q11EdgeS000G004082E2LogDown)) + ((q11EdgeS000G004082E2LogK : Rat) * L2.lo))) = N3.frac (-1979787707478) 1099511627776 := root129_rup_cert (-1979787707478 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082E2LogPositive.lo = N3.frac (-989893853755) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G004082E2LogPositive.hi = N3.frac (-989893853739) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979787707510 : Int) * 549755813888 = (-989893853755 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogK : Rat) * L2.hi))) = q11EdgeS000G004082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979787707478 : Int) * 549755813888 = (-989893853739 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082E2LogY * q11EdgeS000G004082E2LogP6) / ((1 : Rat) - (q11EdgeS000G004082E2LogY ^ 2))))) + ((q11EdgeS000G004082E2LogUp - q11EdgeS000G004082E2LogDown) / q11EdgeS000G004082E2LogDown)) + ((q11EdgeS000G004082E2LogK : Rat) * L2.lo))) = q11EdgeS000G004082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082E2LogValue : QI := ⟨((-989893853755 : Rat) / 549755813888), ((-989893853739 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082E2LogValue_exact : logI q11EdgeS000G004082E2LogArgument = q11EdgeS000G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082E2LogArgument q11EdgeS000G004082E2LogK q11EdgeS000G004082E2LogPositive q11EdgeS000G004082E2LogValue q11EdgeS000G004082E2LogK_exact q11EdgeS000G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2LogArgument = N3.frac (413006530591008198595968250687040192881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (413006530591008198595968250687040192881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413006530591008198595968250687040192880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082E2LogPositive.lo = N3.frac (-989893853755) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G004082E2LogPositive.hi = N3.frac (-989893853739) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G004082E2LogValue.lo = N3.frac (-989893853755) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G004082E2LogValue.hi = N3.frac (-989893853739) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-989893853755 : Int) * 549755813888 = (-989893853755 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G004082E2LogPositive.lo = q11EdgeS000G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-989893853739 : Int) * 549755813888 = (-989893853739 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G004082E2LogPositive.hi = q11EdgeS000G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082E2AtanMagnitude : Rat := ((20318719271518751641 : Rat) / 395193315000000000)
def q11EdgeS000G004082E2AtanReduced : Rat := ((395193315000000000 : Rat) / 20318719271518751641)
def q11EdgeS000G004082E2AtanRatio : Rat := ((395193315000000000 : Rat) / 20318719271518751641)
def q11EdgeS000G004082E2AtanDown : Rat := ((21385188665 : Rat) / 1099511627776)
def q11EdgeS000G004082E2AtanUp : Rat := ((10692594333 : Rat) / 549755813888)
def q11EdgeS000G004082E2AtanIndex : Nat := 0
theorem q11EdgeS000G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082E2AtanArgument = q11EdgeS000G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082E2AtanArgument = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (20318719271518751641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20318719271518751641 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082E2AtanMagnitude = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20318719271518751641 : Int) * 395193315000000000 = (20318719271518751641 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082E2AtanArgument = q11EdgeS000G004082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082E2AtanMagnitude = q11EdgeS000G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G004082E2AtanMagnitude = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (20318719271518751641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19923525956518751640 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (20318719271518751641 : Int) = (395193315000000000 : Int) * 1 * (20318719271518751641 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082E2AtanMagnitude) = N3.frac (395193315000000000) (20318719271518751641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082E2AtanReduced = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hInt14 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 20318719271518751641 = (395193315000000000 : Int) * 20318719271518751641 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082E2AtanMagnitude) = q11EdgeS000G004082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082E2AtanIndex_exact : atIdx q11EdgeS000G004082E2AtanReduced = q11EdgeS000G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G004082E2AtanReduced = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (20318719271518751641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20318719271518751640 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 20318719271518751641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17157172751518751640 rfl
  have hBridge13 : q11EdgeS000G004082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082E2AtanIndex]
theorem q11EdgeS000G004082E2AtanRatio_exact : (q11EdgeS000G004082E2AtanReduced - (q11EdgeS000G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082E2AtanReduced * ((q11EdgeS000G004082E2AtanIndex : Rat) / 4)) = q11EdgeS000G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G004082E2AtanReduced = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 20318719271518751641) * (20318719271518751641 : Int) = (395193315000000000 : Int) * 20318719271518751641 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082E2AtanReduced - ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (20318719271518751641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20318719271518751641 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082E2AtanReduced * ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082E2AtanReduced * ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (20318719271518751641 : Int) = (395193315000000000 : Int) * 20318719271518751641 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082E2AtanReduced - ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082E2AtanReduced * ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (20318719271518751641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082E2AtanRatio = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hInt35 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20318719271518751641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 20318719271518751641 = (395193315000000000 : Int) * 20318719271518751641 := rfl
  have hBridge38 : ((q11EdgeS000G004082E2AtanReduced - ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082E2AtanReduced * ((q11EdgeS000G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082E2AtanDown_exact : rdn q11EdgeS000G004082E2AtanRatio = q11EdgeS000G004082E2AtanDown := by
  have hBridge1 : q11EdgeS000G004082E2AtanRatio = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hInt2 : 0 < (20318719271518751641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21385188665 : Int) * 20318719271518751641 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9243652511936650735 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((21385188665 : Int)+1) * 20318719271518751641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11075066759582100905 rfl
  have hBridge5 : (rdn q11EdgeS000G004082E2AtanRatio) = N3.frac (21385188665) 1099511627776 := root129_rdn_cert (21385188665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21385188665 : Int) * 1099511627776 = (21385188665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082E2AtanRatio) = q11EdgeS000G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082E2AtanUp_exact : rup q11EdgeS000G004082E2AtanRatio = q11EdgeS000G004082E2AtanUp := by
  have hBridge1 : q11EdgeS000G004082E2AtanRatio = N3.frac (395193315000000000) (20318719271518751641) := rfl
  have hInt2 : 0 < (20318719271518751641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21385188666 : Int)-1) * 20318719271518751641 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9243652511936650734 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (21385188666 : Int) * 20318719271518751641 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11075066759582100906 rfl
  have hBridge5 : (rup q11EdgeS000G004082E2AtanRatio) = N3.frac (21385188666) 1099511627776 := root129_rup_cert (21385188666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082E2AtanUp = N3.frac (10692594333) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21385188666 : Int) * 549755813888 = (10692594333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082E2AtanRatio) = q11EdgeS000G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082E2AtanH0 : Rat := ((1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G004082E2AtanH1 : Rat := ((493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G004082E2AtanH2 : Rat := ((1224094263557811958258664401657559321193440333628955627251837649156064015893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082E2AtanH3 : Rat := ((144646104007529643636498171245119094297026513080799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082E2AtanH4 : Rat := ((13294068079112782121427911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082E2AtanP1 : Rat := ((457326294237644482225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082E2AtanP2 : Rat := ((209147339401136576747491148231988340950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082E2AtanP3 : Rat := ((95648577677984681212496143976406388707519361701198042415140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082E2AtanP4 : Rat := ((43742609578574216365524650362245688520615428480634961773414775472023432328687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082E2AtanP5 : Rat := ((20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082E2AtanP6 : Rat := ((9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082E2AtanH6_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 6 0 = q11EdgeS000G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082E2AtanH5_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 5 1 = q11EdgeS000G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-457326294237644482225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH6)) = q11EdgeS000G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 5 0 q11EdgeS000G004082E2AtanH6 q11EdgeS000G004082E2AtanH5 q11EdgeS000G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8006d33ec1143ff : q11EdgeS000G004082E2AtanH4 = N3.frac (13294068079112782121427911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanH4_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 4 2 = q11EdgeS000G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH4 = N3.frac (13294068079112782121427911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8006d33ec1143ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-457326294237644482225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-457326294237644482225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH5) = N3.frac (-457326294237644482225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-457326294237644482225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294068079112782121427911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH5)) = N3.frac (13294068079112782121427911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294068079112782121427911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294068079112782121427911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH5)) = q11EdgeS000G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 4 1 q11EdgeS000G004082E2AtanH5 q11EdgeS000G004082E2AtanH4 q11EdgeS000G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e3bfcf170d7c52c : q11EdgeS000G004082E2AtanH3 = N3.frac (144646104007529643636498171245119094297026513080799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanH3_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 3 3 = q11EdgeS000G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH3 = N3.frac (144646104007529643636498171245119094297026513080799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3bfcf170d7c52c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH4 = N3.frac (13294068079112782121427911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8006d33ec1143ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-457326294237644482225 : Int) * (13294068079112782121427911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6079726889963609380946741970417806987258381975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH4) = N3.frac (-6079726889963609380946741970417806987258381975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6079726889963609380946741970417806987258381975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144646104007529643636498171245119094297026513080799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH4)) = N3.frac (144646104007529643636498171245119094297026513080799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144646104007529643636498171245119094297026513080799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144646104007529643636498171245119094297026513080799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH4)) = q11EdgeS000G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 3 2 q11EdgeS000G004082E2AtanH4 q11EdgeS000G004082E2AtanH3 q11EdgeS000G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd00b1ea4c46dec4 : q11EdgeS000G004082E2AtanH2 = N3.frac (1224094263557811958258664401657559321193440333628955627251837649156064015893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanH2_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 2 4 = q11EdgeS000G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH2 = N3.frac (1224094263557811958258664401657559321193440333628955627251837649156064015893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd00b1ea4c46dec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH3 = N3.frac (144646104007529643636498171245119094297026513080799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3bfcf170d7c52c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-457326294237644482225 : Int) * (144646104007529643636498171245119094297026513080799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-66150466721676428512153271456642055001201381169662145287089667944297775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH3) = N3.frac (-66150466721676428512153271456642055001201381169662145287089667944297775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-66150466721676428512153271456642055001201381169662145287089667944297775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224094263557811958258664401657559321193440333628955627251837649156064015893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH3)) = N3.frac (1224094263557811958258664401657559321193440333628955627251837649156064015893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224094263557811958258664401657559321193440333628955627251837649156064015893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224094263557811958258664401657559321193440333628955627251837649156064015893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH3)) = q11EdgeS000G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 2 3 q11EdgeS000G004082E2AtanH3 q11EdgeS000G004082E2AtanH2 q11EdgeS000G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7cf927f74526b03 : q11EdgeS000G004082E2AtanH1 = N3.frac (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanH1_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 1 5 = q11EdgeS000G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH1 = N3.frac (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7cf927f74526b03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH2 = N3.frac (1224094263557811958258664401657559321193440333628955627251837649156064015893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd00b1ea4c46dec4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-457326294237644482225 : Int) * (1224094263557811958258664401657559321193440333628955627251837649156064015893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-111962098670090529015421318674814535159700368306178289050642546416795608365711366363569231200385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH2) = N3.frac (-111962098670090529015421318674814535159700368306178289050642546416795608365711366363569231200385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-111962098670090529015421318674814535159700368306178289050642546416795608365711366363569231200385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH2)) = N3.frac (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH2)) = q11EdgeS000G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 1 4 q11EdgeS000G004082E2AtanH2 q11EdgeS000G004082E2AtanH1 q11EdgeS000G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9fe71f81e5cdbe97 : q11EdgeS000G004082E2AtanH0 = N3.frac (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanH0_exact : hsum (-q11EdgeS000G004082E2AtanDown ^ 2) 0 6 = q11EdgeS000G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge8 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (-457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082E2AtanH0 = N3.frac (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fe71f81e5cdbe97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082E2AtanH1 = N3.frac (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7cf927f74526b03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-457326294237644482225 : Int) * (493301043199060138504234592806491723938065044296080611568715968860515961046962255688940672851148671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-225599538029790348417361313856267535027698807592881490234088166910708018821402147161457268863198602209909614416291872975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH1) = N3.frac (-225599538029790348417361313856267535027698807592881490234088166910708018821402147161457268863198602209909614416291872975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-225599538029790348417361313856267535027698807592881490234088166910708018821402147161457268863198602209909614416291872975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH1)) = N3.frac (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082E2AtanDown ^ 2)) * q11EdgeS000G004082E2AtanH1)) = q11EdgeS000G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082E2AtanDown ^ 2) 0 5 q11EdgeS000G004082E2AtanH1 q11EdgeS000G004082E2AtanH0 q11EdgeS000G004082E2AtanH1_exact hBridge33
theorem q11EdgeS000G004082E2AtanP0_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7cfb8a7f4e12f8ad : q11EdgeS000G004082E2AtanP1 = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP1_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP1 = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cfb8a7f4e12f8ad
  have hBridge2 : q11EdgeS000G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP0 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457326294237644482225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (457326294237644482225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP0 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 0 q11EdgeS000G004082E2AtanP0 q11EdgeS000G004082E2AtanP1 q11EdgeS000G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78fc2a5b60f9adf3 : q11EdgeS000G004082E2AtanP2 = N3.frac (209147339401136576747491148231988340950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP2_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP2 = N3.frac (209147339401136576747491148231988340950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78fc2a5b60f9adf3
  have hBridge2 : q11EdgeS000G004082E2AtanP1 = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cfb8a7f4e12f8ad
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457326294237644482225 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (209147339401136576747491148231988340950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP1 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (209147339401136576747491148231988340950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209147339401136576747491148231988340950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (209147339401136576747491148231988340950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP1 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 1 q11EdgeS000G004082E2AtanP1 q11EdgeS000G004082E2AtanP2 q11EdgeS000G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a615949e3c717bc : q11EdgeS000G004082E2AtanP3 = N3.frac (95648577677984681212496143976406388707519361701198042415140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP3_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP3 = N3.frac (95648577677984681212496143976406388707519361701198042415140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a615949e3c717bc
  have hBridge2 : q11EdgeS000G004082E2AtanP2 = N3.frac (209147339401136576747491148231988340950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78fc2a5b60f9adf3
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209147339401136576747491148231988340950625 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (95648577677984681212496143976406388707519361701198042415140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP2 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (95648577677984681212496143976406388707519361701198042415140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95648577677984681212496143976406388707519361701198042415140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (95648577677984681212496143976406388707519361701198042415140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP2 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 2 q11EdgeS000G004082E2AtanP2 q11EdgeS000G004082E2AtanP3 q11EdgeS000G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d27aa9450b00ae6f : q11EdgeS000G004082E2AtanP4 = N3.frac (43742609578574216365524650362245688520615428480634961773414775472023432328687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP4_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP4 = N3.frac (43742609578574216365524650362245688520615428480634961773414775472023432328687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d27aa9450b00ae6f
  have hBridge2 : q11EdgeS000G004082E2AtanP3 = N3.frac (95648577677984681212496143976406388707519361701198042415140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a615949e3c717bc
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95648577677984681212496143976406388707519361701198042415140625 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43742609578574216365524650362245688520615428480634961773414775472023432328687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP3 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (43742609578574216365524650362245688520615428480634961773414775472023432328687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43742609578574216365524650362245688520615428480634961773414775472023432328687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43742609578574216365524650362245688520615428480634961773414775472023432328687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP3 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 3 q11EdgeS000G004082E2AtanP3 q11EdgeS000G004082E2AtanP4 q11EdgeS000G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_35ce4ec913c22f6a : q11EdgeS000G004082E2AtanP5 = N3.frac (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP5_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP5 = N3.frac (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35ce4ec913c22f6a
  have hBridge2 : q11EdgeS000G004082E2AtanP4 = N3.frac (43742609578574216365524650362245688520615428480634961773414775472023432328687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d27aa9450b00ae6f
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43742609578574216365524650362245688520615428480634961773414775472023432328687890625 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP4 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP4 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 4 q11EdgeS000G004082E2AtanP4 q11EdgeS000G004082E2AtanP5 q11EdgeS000G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80d47ee301c7611c : q11EdgeS000G004082E2AtanP6 = N3.frac (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanP6_exact : (q11EdgeS000G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G004082E2AtanP6 = N3.frac (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80d47ee301c7611c
  have hBridge2 : q11EdgeS000G004082E2AtanP5 = N3.frac (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35ce4ec913c22f6a
  have hBridge3 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21385188665 : Int) * (21385188665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (457326294237644482225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082E2AtanDown ^ 2) = (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanDown) := pow_two q11EdgeS000G004082E2AtanDown
  have hBridge10 : (q11EdgeS000G004082E2AtanDown ^ 2) = N3.frac (457326294237644482225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20004645538853437978870132817731805124421431842991117574294460921338399075252261451026953531205556640625 : Int) * (457326294237644482225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082E2AtanP5 * (q11EdgeS000G004082E2AtanDown ^ 2)) = N3.frac (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082E2AtanP5 * (q11EdgeS000G004082E2AtanDown ^ 2)) = q11EdgeS000G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082E2AtanDown ^ 2) 5 q11EdgeS000G004082E2AtanP5 q11EdgeS000G004082E2AtanP6 q11EdgeS000G004082E2AtanP5_exact hBridge19
def q11EdgeS000G004082E2AtanSeries : QI := ⟨((601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Rat) / (9009 * 2 ^ 520)), ((601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G004082E2AtanShifted : QI := ⟨((601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Rat) / (9009 * 2 ^ 520)), ((601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G004082E2AtanPositive : QI := ⟨((4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082E2AtanValue : QI := ⟨((213215791689 : Rat) / 137438953472), ((852863166757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ae53ac5733463cff : q11EdgeS000G004082E2AtanSeries.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_996bbfeb2ba2dd9a : q11EdgeS000G004082E2AtanSeries.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanSeries_exact : atser q11EdgeS000G004082E2AtanRatio = q11EdgeS000G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082E2AtanRatio q11EdgeS000G004082E2AtanDown q11EdgeS000G004082E2AtanUp q11EdgeS000G004082E2AtanH0 q11EdgeS000G004082E2AtanP6 q11EdgeS000G004082E2AtanSeries
    q11EdgeS000G004082E2AtanDown_exact q11EdgeS000G004082E2AtanUp_exact q11EdgeS000G004082E2AtanH0_exact q11EdgeS000G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2AtanDown = N3.frac (21385188665) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082E2AtanUp = N3.frac (10692594333) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082E2AtanH0 = N3.frac (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fe71f81e5cdbe97
  have hBridge7 : q11EdgeS000G004082E2AtanP6 = N3.frac (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80d47ee301c7611c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21385188665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21385188665 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (21385188665 : Int) * (1789273565976197862283134624884230961375458415623059012901412845915758094038849545731182772554272318582870988562697721036593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (38263952781698316184294521600743282892448506118961100515325382754963061537521609375010888964670897484681681527768347945733080673818345 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) = N3.frac (38263952781698316184294521600743282892448506118961100515325382754963061537521609375010888964670897484681681527768347945733080673818345) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21385188665 : Int) * (9148650411821469431211009537470807127468717446636450548191107109100820704315104146765961636326078137106600981654238525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) = N3.frac (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat)) = N3.frac (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((38263952781698316184294521600743282892448506118961100515325382754963061537521609375010888964670897484681681527768347945733080673818345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) - ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat))) = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((38263952781698316184294521600743282892448506118961100515325382754963061537521609375010888964670897484681681527768347945733080673818345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (195645615086932070083977678383927597350745226481897564639009500003343789268116681787713939192985298421556399209550094662389908447265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (601357646218031388702132511105808907839448993678696121142921253286946046302792783827912171609137519669016848666901714027563011646698301851499629493601811861485 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) + ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat))) = N3.frac (601357646218031388702132511105808907839448993678696121142921253286946046302792783827912171609137519669016848666901714027563011646698301851499629493601811861485) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10692594333 : Int) * 1099511627776 - (21385188665 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082E2AtanUp - q11EdgeS000G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((601357646218031388702132511105808907839448993678696121142921253286946046302792783827912171609137519669016848666901714027563011646698301851499629493601811861485 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) + ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G004082E2AtanUp - q11EdgeS000G004082E2AtanDown)) = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082E2AtanSeries.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae53ac5733463cff
  have hBridge52 : q11EdgeS000G004082E2AtanSeries.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996bbfeb2ba2dd9a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) - ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat))) = q11EdgeS000G004082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanH0) + ((q11EdgeS000G004082E2AtanDown * q11EdgeS000G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G004082E2AtanUp - q11EdgeS000G004082E2AtanDown)) = q11EdgeS000G004082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55a2ef4c73bf68bb : q11EdgeS000G004082E2AtanShifted.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abdbdd4a1eee065e : q11EdgeS000G004082E2AtanShifted.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanShifted_exact : atanS q11EdgeS000G004082E2AtanReduced = q11EdgeS000G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082E2AtanReduced q11EdgeS000G004082E2AtanRatio q11EdgeS000G004082E2AtanIndex q11EdgeS000G004082E2AtanSeries q11EdgeS000G004082E2AtanShifted
    q11EdgeS000G004082E2AtanIndex_exact q11EdgeS000G004082E2AtanRatio_exact q11EdgeS000G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2AtanSeries.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae53ac5733463cff
  have hBridge5 : q11EdgeS000G004082E2AtanSeries.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996bbfeb2ba2dd9a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082E2AtanSeries.lo) = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082E2AtanSeries.hi) = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082E2AtanShifted.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a2ef4c73bf68bb
  have hBridge17 : q11EdgeS000G004082E2AtanShifted.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abdbdd4a1eee065e
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082E2AtanSeries.lo) = q11EdgeS000G004082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082E2AtanSeries.hi) = q11EdgeS000G004082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c3fdbc7e2b33a6bc : q11EdgeS000G004082E2AtanPositive.lo = N3.frac (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fce648b8a75e23d5 : q11EdgeS000G004082E2AtanPositive.hi = N3.frac (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082E2AtanPositive_exact : atanP q11EdgeS000G004082E2AtanMagnitude = q11EdgeS000G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082E2AtanMagnitude q11EdgeS000G004082E2AtanReduced q11EdgeS000G004082E2AtanShifted q11EdgeS000G004082E2AtanPositive
    q11EdgeS000G004082E2AtanReduced_exact q11EdgeS000G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2AtanMagnitude = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (20318719271518751641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19923525956518751640 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082E2AtanShifted.lo = N3.frac (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a2ef4c73bf68bb
  have hBridge24 : q11EdgeS000G004082E2AtanShifted.hi = N3.frac (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abdbdd4a1eee065e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (601357646246155221391929285118325717282655628927185241810189978385036191352057757822939440080801357351515847835080594850035763912363392664394337655926180057069 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082E2AtanShifted.hi) = N3.frac (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (601357646218031388701861346283298419990312600616455997492993120403042136278203116660907537117211909948059077147180236403950734477393865420297557080493901705235 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082E2AtanShifted.lo) = N3.frac (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082E2AtanPositive.lo = N3.frac (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3fdbc7e2b33a6bc
  have hBridge46 : q11EdgeS000G004082E2AtanPositive.hi = N3.frac (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce648b8a75e23d5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082E2AtanShifted.hi) = q11EdgeS000G004082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082E2AtanShifted.lo) = q11EdgeS000G004082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082E2AtanValue_exact : atanI q11EdgeS000G004082E2AtanArgument = q11EdgeS000G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082E2AtanArgument q11EdgeS000G004082E2AtanMagnitude q11EdgeS000G004082E2AtanPositive q11EdgeS000G004082E2AtanValue
    q11EdgeS000G004082E2AtanMagnitude_exact q11EdgeS000G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2AtanArgument = N3.frac (20318719271518751641) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (20318719271518751641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20318719271518751641 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082E2AtanPositive.lo = N3.frac (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3fdbc7e2b33a6bc
  have hBridge10 : q11EdgeS000G004082E2AtanPositive.hi = N3.frac (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce648b8a75e23d5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705726333512 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 655637612467328323956847292514767709096591661500500281193242629642189455162870226673129839255479511092855797150796987607393307616897039196013479573133604800112748749737951232 rfl
  have hInt13 : (4574924661472152026776765996813473738428479981963709106723526811939344045522756355509615301165572433623644965282437230853897595953697651928215422816903124550183170927630374307 : Int) * 1099511627776 < ((1705726333512 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2293359986186305886738035305357216367135381157779696787652254563875617482018101079821208186920927544084378016579721880364810518805291111405730190932135233599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082E2AtanPositive.lo) = N3.frac (1705726333512) 1099511627776 := root129_rdn_cert (1705726333512 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705726333514 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 655637628708047766465585508300428524556945877758045003393272044478485720557793294081442342613476150443183702041938695674406078811304775018296737932444690105878453218101428223 rfl
  have hInt17 : (4574924661474834124483053413665978368955787767861730797383350011643463885301364815403942302671582790129743437896219919820702213416645893626407815218613243460219515317754374749 : Int) * 1099511627776 ≤ (1705726333514 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2293359969945586444229297089571555551675026941522152065452225149039321216623178012412895683562930904734050111688580172297797747610883375583446932572824148294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082E2AtanPositive.hi) = N3.frac (1705726333514) 1099511627776 := root129_rup_cert (1705726333514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082E2AtanValue.lo = N3.frac (213215791689) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G004082E2AtanValue.hi = N3.frac (852863166757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705726333512 : Int) * 137438953472 = (213215791689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082E2AtanPositive.lo) = q11EdgeS000G004082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705726333514 : Int) * 549755813888 = (852863166757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082E2AtanPositive.hi) = q11EdgeS000G004082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082E2 : EV := ⟨⟨((-104448635189 : Rat) / 137438953472), ((-26112158797 : Rat) / 34359738368)⟩, ⟨((-989893853755 : Rat) / 1099511627776), ((-989893853739 : Rat) / 1099511627776)⟩, ⟨((213215791689 : Rat) / 137438953472), ((852863166757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082E2AtU_exact : edge q11EdgeS000G004082E2U q11EdgeS000G004082Y = q11EdgeS000G004082E2 := by
  refine q11Edge082_exact q11EdgeS000G004082E2U q11EdgeS000G004082Y q11EdgeS000G004082E2LogArgument q11EdgeS000G004082E2AtanArgument q11EdgeS000G004082E2LogValue q11EdgeS000G004082E2AtanValue q11EdgeS000G004082E2
    q11EdgeS000G004082E2LogArgument_exact q11EdgeS000G004082E2AtanArgument_exact q11EdgeS000G004082E2LogValue_exact q11EdgeS000G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082E2U = N3.frac (20318719271518751641) (50000595632258045000) := rfl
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
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (20318719271518751641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20318719271518751641 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082E2LogValue.lo = N3.frac (-989893853755) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G004082E2LogValue.hi = N3.frac (-989893853739) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-989893853755 : Int) * (1099511627776 : Int) = (-989893853755 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) = N3.frac (-989893853755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-989893853739 : Int) * (1099511627776 : Int) = (-989893853739 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) = N3.frac (-989893853739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082E2AtanValue.lo = N3.frac (213215791689) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G004082E2AtanValue.hi = N3.frac (852863166757) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-989893853755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089405481531 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2089405481531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20318719271518751641 : Int) * (-2089405481531 : Int) * (54976236293393598952421457920000 : Int) = (-42454043423600846806159601442371 : Int) * 50000595632258045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (-42454043423600846806159601442371) (54976236293393598952421457920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (213215791689 : Int) * (21475092302106874590789632 : Int) = (263317048524766746984375 : Int) * 10000119126451609 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.lo) = N3.frac (263317048524766746984375) (21475092302106874590789632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (54976236293393598952421457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42454043423600846806159601442371 : Int) * 21475092302106874590789632 + (263317048524766746984375 : Int) * 54976236293393598952421457920000) * (54976236293393598952421457920000 : Int) = (-41779951779377443933879601442371 : Int) * 54976236293393598952421457920000 * 21475092302106874590789632 := rfl
  have hBridge57 : ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.lo)) = N3.frac (-41779951779377443933879601442371) (54976236293393598952421457920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-989893853739 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089405481515 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2089405481515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (646779250510512928852017152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20318719271518751641 : Int) * (-2089405481515 : Int) * (646779250510512928852017152000 : Int) = (-499459334391479379974297663719 : Int) * 50000595632258045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (-499459334391479379974297663719) (646779250510512928852017152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (852863166757 : Int) * (85900369208427498363158528 : Int) = (1053268194100301967046875 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.hi) = N3.frac (1053268194100301967046875) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (646779250510512928852017152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995247258678719790484291584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-499459334391479379974297663719 : Int) * 85900369208427498363158528 + (1053268194100301967046875 : Int) * 646779250510512928852017152000) * (10995247258678719790484291584000 : Int) = (-8355990355810310807781060283223 : Int) * 646779250510512928852017152000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.hi)) = N3.frac (-8355990355810310807781060283223) (10995247258678719790484291584000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54976236293393598952421457920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-835589081512 : Int) * 54976236293393598952421457920000 ≤ (-41779951779377443933879601442371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37355694515793914989302308143104 rfl
  have hInt80 : (-41779951779377443933879601442371 : Int) * 1099511627776 < ((-835589081512 : Int)+1) * 54976236293393598952421457920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17620541777599683963119149776895 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.lo))) = N3.frac (-835589081512) 1099511627776 := root129_rdn_cert (-835589081512 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995247258678719790484291584000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-835589081504 : Int)-1) * 10995247258678719790484291584000 < (-8355990355810310807781060283223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2168353872196205175457240317951 rfl
  have hInt84 : (-8355990355810310807781060283223 : Int) * 1099511627776 ≤ (-835589081504 : Int) * 10995247258678719790484291584000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8826893386482514615027051266048 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.hi))) = N3.frac (-835589081504) 1099511627776 := root129_rup_cert (-835589081504 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082E2.g.lo = N3.frac (-104448635189) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-835589081512 : Int) * 137438953472 = (-104448635189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.lo))) = q11EdgeS000G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082E2.g.hi = N3.frac (-26112158797) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-835589081504 : Int) * 34359738368 = (-26112158797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082E2AtanValue.hi))) = q11EdgeS000G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082E2.l.lo = N3.frac (-989893853755) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-989893853755 : Int) * 1099511627776 = (-989893853755 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.lo) = q11EdgeS000G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082E2.l.hi = N3.frac (-989893853739) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-989893853739 : Int) * 1099511627776 = (-989893853739 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082E2LogValue.hi) = q11EdgeS000G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082E2.a.lo = N3.frac (213215791689) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213215791689 : Int) * 137438953472 = (213215791689 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G004082E2AtanValue.lo = q11EdgeS000G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082E2.a.hi = N3.frac (852863166757) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852863166757 : Int) * 549755813888 = (852863166757 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082E2AtanValue.hi = q11EdgeS000G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082E2_exact : edge (q11EdgeS000G004082X - 2) q11EdgeS000G004082Y = q11EdgeS000G004082E2 := by
  rw [q11EdgeS000G004082E2U_exact]
  exact q11EdgeS000G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
