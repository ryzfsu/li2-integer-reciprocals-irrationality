/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082E2U : Rat := ((1785328654839449633801 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082E2LogArgument : Rat := ((6195419057721919923856640155396633001707601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082E2AtanArgument : Rat := ((1785328654839449633801 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082E2U_exact : q11EdgeS003G024082X - 2 = q11EdgeS003G024082E2U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 1 - (2 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (1785328654839449633801 : Int) * 5114720186568947245000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082X - (2 : Rat)) = N3.frac (1785328654839449633801) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082E2U = N3.frac (1785328654839449633801) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1785328654839449633801 : Int) * 5114720186568947245000 = (1785328654839449633801 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - (2 : Rat)) = q11EdgeS003G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082E2LogArgument_exact : q11EdgeS003G024082E2U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082E2LogArgument := by
  have hBridge1 : q11EdgeS003G024082E2U = N3.frac (1785328654839449633801) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1785328654839449633801 : Int) * (1785328654839449633801 : Int) * (26160362586895886513864876107593090025000000 : Int) = (3187398405790838686334140155396633001707601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082E2U * q11EdgeS003G024082E2U) = N3.frac (3187398405790838686334140155396633001707601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2U ^ 2) = (q11EdgeS003G024082E2U * q11EdgeS003G024082E2U) := pow_two q11EdgeS003G024082E2U
  have hBridge8 : (q11EdgeS003G024082E2U ^ 2) = N3.frac (3187398405790838686334140155396633001707601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3187398405790838686334140155396633001707601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082E2U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082E2LogArgument = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 = (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082E2U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082E2AtanArgument_exact : q11EdgeS003G024082E2U / q11EdgeS003G024082Y = q11EdgeS003G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G024082E2U = N3.frac (1785328654839449633801) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1785328654839449633801 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (1785328654839449633801 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082E2U / q11EdgeS003G024082Y) = N3.frac (1785328654839449633801) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082E2AtanArgument = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1785328654839449633801 : Int) * 1734364624850000000000 = (1785328654839449633801 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082E2U / q11EdgeS003G024082Y) = q11EdgeS003G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082E2LogK : Int := -2
def q11EdgeS003G024082E2LogDown : Rat := ((1041565883543 : Rat) / 1099511627776)
def q11EdgeS003G024082E2LogUp : Rat := ((130195735443 : Rat) / 137438953472)
def q11EdgeS003G024082E2LogY : Rat := ((-57945744233 : Rat) / 2141077511319)
theorem q11EdgeS003G024082E2LogK_exact : logRed q11EdgeS003G024082E2LogArgument = q11EdgeS003G024082E2LogK := by
  have hBridge1 : q11EdgeS003G024082E2LogArgument = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2805737713549745484874901678790499020052401 : Int) * 6195419057721919923856640155396633001707601 + (-664467888919952542069156663691143532734940 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082E2LogArgument.num = (6195419057721919923856640155396633001707601 : Int) ∧ q11EdgeS003G024082E2LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (2805737713549745484874901678790499020052401) (-664467888919952542069156663691143532734940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6195419057721919923856640155396633001707601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6195419057721919923856640155396633001707601 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6195419057721919923856640155396633001707601 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6195419057721919923856640155396633001707601 : Int) * 4 * (6540090646723971628466219026898272506250000 : Int) = (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G024082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6195419057721919923856640155396633001707601) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6540090646723971628466219026898272506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540090646723971628466219026898272506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6195419057721919923856640155396633001707601 : Int) * 3 ≤ (4 : Int) * 6540090646723971628466219026898272506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7574105413730126742294955641403191019877197 rfl
  have hBridge43 : (q11EdgeS003G024082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6540090646723971628466219026898272506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540090646723971628466219026898272506249999 rfl
  have hInt46 : (2 : Int) * 6540090646723971628466219026898272506250000 ≤ (6195419057721919923856640155396633001707601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5506075879717816514637482412393353992622803 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6195419057721919923856640155396633001707601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G024082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G024082E2LogDown_exact : rdn (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK) = q11EdgeS003G024082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G024082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G024082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G024082E2LogArgument = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := rfl
  have hInt11 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6195419057721919923856640155396633001707601 : Int) * 4 * (6540090646723971628466219026898272506250000 : Int) = (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK) = N3.frac (6195419057721919923856640155396633001707601) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6540090646723971628466219026898272506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1041565883543 : Int) * 6540090646723971628466219026898272506250000 ≤ (6195419057721919923856640155396633001707601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3916490194058442246580656864539123458175376 rfl
  have hInt19 : (6195419057721919923856640155396633001707601 : Int) * 1099511627776 < ((1041565883543 : Int)+1) * 6540090646723971628466219026898272506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2623600452665529381885562162359149048074623 rfl
  have hBridge20 : (rdn (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK)) = N3.frac (1041565883543) 1099511627776 := root129_rdn_cert (1041565883543 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G024082E2LogDown = N3.frac (1041565883543) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1041565883543 : Int) * 1099511627776 = (1041565883543 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK)) = q11EdgeS003G024082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G024082E2LogUp_exact : rup (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK) = q11EdgeS003G024082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G024082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G024082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G024082E2LogArgument = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := rfl
  have hInt18 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6195419057721919923856640155396633001707601 : Int) * 4 * (6540090646723971628466219026898272506250000 : Int) = (6195419057721919923856640155396633001707601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK) = N3.frac (6195419057721919923856640155396633001707601) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6540090646723971628466219026898272506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1041565883544 : Int)-1) * 6540090646723971628466219026898272506250000 < (6195419057721919923856640155396633001707601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3916490194058442246580656864539123458175375 rfl
  have hInt26 : (6195419057721919923856640155396633001707601 : Int) * 1099511627776 ≤ (1041565883544 : Int) * 6540090646723971628466219026898272506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623600452665529381885562162359149048074624 rfl
  have hBridge27 : (rup (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK)) = N3.frac (1041565883544) 1099511627776 := root129_rup_cert (1041565883544 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G024082E2LogUp = N3.frac (130195735443) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1041565883544 : Int) * 137438953472 = (130195735443 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G024082E2LogArgument / pow2z q11EdgeS003G024082E2LogK)) = q11EdgeS003G024082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G024082E2LogY_exact : logCoordinate q11EdgeS003G024082E2LogDown = q11EdgeS003G024082E2LogY := by
  have hBridge1 : q11EdgeS003G024082E2LogDown = N3.frac (1041565883543) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041565883543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57945744233 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082E2LogDown - (1 : Rat)) = N3.frac (-57945744233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041565883543 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141077511319 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082E2LogDown + (1 : Rat)) = N3.frac (2141077511319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57945744233 : Int) * 1099511627776 * (2141077511319 : Int) = (-57945744233 : Int) * 1099511627776 * (2141077511319 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082E2LogDown - (1 : Rat)) / (q11EdgeS003G024082E2LogDown + (1 : Rat))) = N3.frac (-57945744233) (2141077511319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082E2LogDown = ((q11EdgeS003G024082E2LogDown - (1 : Rat)) / (q11EdgeS003G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082E2LogDown = N3.frac (-57945744233) (2141077511319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt23 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57945744233 : Int) * 2141077511319 = (-57945744233 : Int) * 2141077511319 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082E2LogDown = q11EdgeS003G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082E2LogH0 : Rat := ((259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164 : Rat) / 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795)
def q11EdgeS003G024082E2LogH1 : Rat := ((18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721 : Rat) / 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595)
def q11EdgeS003G024082E2LogH2 : Rat := ((2473951000741222134692780018017314494770705229702660410847318851594558198304 : Rat) / 12363283106997633952980210046732093913002129509731221433615285447436109870395)
def q11EdgeS003G024082E2LogH3 : Rat := ((77098952636673833084332462064748409707518664320605 : Rat) / 539385205318089125508833061521273900468227516559439)
def q11EdgeS003G024082E2LogH4 : Rat := ((1868761532878075354783036 : Rat) / 16808780668078529434772457)
def q11EdgeS003G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082E2LogP1 : Rat := ((3357709274716252758289 : Rat) / 4584212909475962573119761)
def q11EdgeS003G024082E2LogP2 : Rat := ((11274211573515544134583129358128600658207521 : Rat) / 21015007999406069825019469929400281836424448697121)
def q11EdgeS003G024082E2LogP3 : Rat := ((37855524765506460460910352956741951552630801802870671842814891569 : Rat) / 96337270963617926906339299065444887633782827348554972209989237252748908081)
def q11EdgeS003G024082E2LogP4 : Rat := ((127107846604391841626284558834642130122350111809927392614998024432294443638340700965441 : Rat) / 441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641)
def q11EdgeS003G024082E2LogP5 : Rat := ((426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449 : Rat) / 2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801)
def q11EdgeS003G024082E2LogP6 : Rat := ((1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761 : Rat) / 9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561)
theorem q11EdgeS003G024082E2LogH6_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 6 0 = q11EdgeS003G024082E2LogH6 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082E2LogH5_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 5 1 = q11EdgeS003G024082E2LogH5 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4584212909475962573119761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH6)) = q11EdgeS003G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 5 0 q11EdgeS003G024082E2LogH6 q11EdgeS003G024082E2LogH5 q11EdgeS003G024082E2LogH6_exact hBridge32
theorem q11EdgeS003G024082E2LogH4_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 4 2 = q11EdgeS003G024082E2LogH4 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH4 = N3.frac (1868761532878075354783036) (16808780668078529434772457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50426342004235588304317371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (1 : Int) * (50426342004235588304317371 : Int) = (3357709274716252758289 : Int) * 4584212909475962573119761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH5) = N3.frac (3357709274716252758289) (50426342004235588304317371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50426342004235588304317371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16808780668078529434772457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50426342004235588304317371 + (3357709274716252758289 : Int) * 9) * (16808780668078529434772457 : Int) = (1868761532878075354783036 : Int) * 9 * 50426342004235588304317371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH5)) = N3.frac (1868761532878075354783036) (16808780668078529434772457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16808780668078529434772457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16808780668078529434772457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1868761532878075354783036 : Int) * 16808780668078529434772457 = (1868761532878075354783036 : Int) * 16808780668078529434772457 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH5)) = q11EdgeS003G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 4 1 q11EdgeS003G024082E2LogH5 q11EdgeS003G024082E2LogH4 q11EdgeS003G024082E2LogH5_exact hBridge32
theorem q11EdgeS003G024082E2LogH3_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 3 3 = q11EdgeS003G024082E2LogH3 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH3 = N3.frac (77098952636673833084332462064748409707518664320605) (539385205318089125508833061521273900468227516559439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH4 = N3.frac (1868761532878075354783036) (16808780668078529434772457) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16808780668078529434772457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77055029331155589358404723074467700066889645222777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (1868761532878075354783036 : Int) * (77055029331155589358404723074467700066889645222777 : Int) = (6274757931177675132534141468672805804145585404 : Int) * 4584212909475962573119761 * 16808780668078529434772457 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH4) = N3.frac (6274757931177675132534141468672805804145585404) (77055029331155589358404723074467700066889645222777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77055029331155589358404723074467700066889645222777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539385205318089125508833061521273900468227516559439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77055029331155589358404723074467700066889645222777 + (6274757931177675132534141468672805804145585404 : Int) * 7) * (539385205318089125508833061521273900468227516559439 : Int) = (77098952636673833084332462064748409707518664320605 : Int) * 7 * 77055029331155589358404723074467700066889645222777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH4)) = N3.frac (77098952636673833084332462064748409707518664320605) (539385205318089125508833061521273900468227516559439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539385205318089125508833061521273900468227516559439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539385205318089125508833061521273900468227516559439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77098952636673833084332462064748409707518664320605 : Int) * 539385205318089125508833061521273900468227516559439 = (77098952636673833084332462064748409707518664320605 : Int) * 539385205318089125508833061521273900468227516559439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH4)) = q11EdgeS003G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 3 2 q11EdgeS003G024082E2LogH4 q11EdgeS003G024082E2LogH3 q11EdgeS003G024082E2LogH4_exact hBridge32
theorem q11EdgeS003G024082E2LogH2_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 2 4 = q11EdgeS003G024082E2LogH2 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH2 = N3.frac (2473951000741222134692780018017314494770705229702660410847318851594558198304) (12363283106997633952980210046732093913002129509731221433615285447436109870395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH3 = N3.frac (77098952636673833084332462064748409707518664320605) (539385205318089125508833061521273900468227516559439) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539385205318089125508833061521273900468227516559439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2472656621399526790596042009346418782600425901946244286723057089487221974079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (77098952636673833084332462064748409707518664320605 : Int) * (2472656621399526790596042009346418782600425901946244286723057089487221974079 : Int) = (258875868339068819347601734179142434055865551283224824852352421467244845 : Int) * 4584212909475962573119761 * 539385205318089125508833061521273900468227516559439 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH3) = N3.frac (258875868339068819347601734179142434055865551283224824852352421467244845) (2472656621399526790596042009346418782600425901946244286723057089487221974079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2472656621399526790596042009346418782600425901946244286723057089487221974079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12363283106997633952980210046732093913002129509731221433615285447436109870395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2472656621399526790596042009346418782600425901946244286723057089487221974079 + (258875868339068819347601734179142434055865551283224824852352421467244845 : Int) * 5) * (12363283106997633952980210046732093913002129509731221433615285447436109870395 : Int) = (2473951000741222134692780018017314494770705229702660410847318851594558198304 : Int) * 5 * 2472656621399526790596042009346418782600425901946244286723057089487221974079 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH3)) = N3.frac (2473951000741222134692780018017314494770705229702660410847318851594558198304) (12363283106997633952980210046732093913002129509731221433615285447436109870395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12363283106997633952980210046732093913002129509731221433615285447436109870395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12363283106997633952980210046732093913002129509731221433615285447436109870395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2473951000741222134692780018017314494770705229702660410847318851594558198304 : Int) * 12363283106997633952980210046732093913002129509731221433615285447436109870395 = (2473951000741222134692780018017314494770705229702660410847318851594558198304 : Int) * 12363283106997633952980210046732093913002129509731221433615285447436109870395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH3)) = q11EdgeS003G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 2 3 q11EdgeS003G024082E2LogH3 q11EdgeS003G024082E2LogH2 q11EdgeS003G024082E2LogH3_exact hBridge32
theorem q11EdgeS003G024082E2LogH1_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 1 5 = q11EdgeS003G024082E2LogH1 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH1 = N3.frac (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721) (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH2 = N3.frac (2473951000741222134692780018017314494770705229702660410847318851594558198304) (12363283106997633952980210046732093913002129509731221433615285447436109870395) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12363283106997633952980210046732093913002129509731221433615285447436109870395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (2473951000741222134692780018017314494770705229702660410847318851594558198304 : Int) * (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) = (8306808220382356663904756844817188339184626077132821211342980556624951853472942026733578241741856 : Int) * 4584212909475962573119761 * 12363283106997633952980210046732093913002129509731221433615285447436109870395 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH2) = N3.frac (8306808220382356663904756844817188339184626077132821211342980556624951853472942026733578241741856) (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 + (8306808220382356663904756844817188339184626077132821211342980556624951853472942026733578241741856 : Int) * 3) * (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) = (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721 : Int) * 3 * 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH2)) = N3.frac (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721) (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721 : Int) * 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 = (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721 : Int) * 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH2)) = q11EdgeS003G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 1 4 q11EdgeS003G024082E2LogH2 q11EdgeS003G024082E2LogH1 q11EdgeS003G024082E2LogH2_exact hBridge32
theorem q11EdgeS003G024082E2LogH0_exact : hsum (q11EdgeS003G024082E2LogY ^ 2) 0 6 = q11EdgeS003G024082E2LogH0 := by
  have hBridge1 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt2 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge6 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge8 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E2LogH0 = N3.frac (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164) (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E2LogH1 = N3.frac (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721) (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595) := rfl
  have hInt19 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3357709274716252758289 : Int) * (18900280815755262969838319832548325059122719839049306298332218584572510479989947354209832471749533721 : Int) * (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) = (63461648189803110054856286893240876496615065131163270188443548842066743645801365711220276565824442584152630751215867763369 : Int) * 4584212909475962573119761 * 56675922022604641839523245227110523612350605638916520431362626812047656584409423236549296680523375595 := rfl
  have hBridge23 : ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH1) = N3.frac (63461648189803110054856286893240876496615065131163270188443548842066743645801365711220276565824442584152630751215867763369) (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 + (63461648189803110054856286893240876496615065131163270188443548842066743645801365711220276565824442584152630751215867763369 : Int) * 1) * (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) = (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164 : Int) * 1 * 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH1)) = N3.frac (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164) (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164 : Int) * 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 = (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164 : Int) * 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082E2LogY ^ 2) * q11EdgeS003G024082E2LogH1)) = q11EdgeS003G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 0 5 q11EdgeS003G024082E2LogH1 q11EdgeS003G024082E2LogH0 q11EdgeS003G024082E2LogH1_exact hBridge32
theorem q11EdgeS003G024082E2LogP0_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082E2LogP0 := by
  have hBridge1 : q11EdgeS003G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082E2LogP1_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082E2LogP1 := by
  have hBridge1 : q11EdgeS003G024082E2LogP1 = N3.frac (3357709274716252758289) (4584212909475962573119761) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3357709274716252758289 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 1 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP0 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3357709274716252758289 : Int) * 4584212909475962573119761 = (3357709274716252758289 : Int) * 4584212909475962573119761 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP0 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 0 q11EdgeS003G024082E2LogP0 q11EdgeS003G024082E2LogP1 q11EdgeS003G024082E2LogP0_exact hBridge19
theorem q11EdgeS003G024082E2LogP2_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082E2LogP2 := by
  have hBridge1 : q11EdgeS003G024082E2LogP2 = N3.frac (11274211573515544134583129358128600658207521) (21015007999406069825019469929400281836424448697121) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP1 = N3.frac (3357709274716252758289) (4584212909475962573119761) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21015007999406069825019469929400281836424448697121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3357709274716252758289 : Int) * (3357709274716252758289 : Int) * (21015007999406069825019469929400281836424448697121 : Int) = (11274211573515544134583129358128600658207521 : Int) * 4584212909475962573119761 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP1 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (11274211573515544134583129358128600658207521) (21015007999406069825019469929400281836424448697121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21015007999406069825019469929400281836424448697121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21015007999406069825019469929400281836424448697121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11274211573515544134583129358128600658207521 : Int) * 21015007999406069825019469929400281836424448697121 = (11274211573515544134583129358128600658207521 : Int) * 21015007999406069825019469929400281836424448697121 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP1 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 1 q11EdgeS003G024082E2LogP1 q11EdgeS003G024082E2LogP2 q11EdgeS003G024082E2LogP1_exact hBridge19
theorem q11EdgeS003G024082E2LogP3_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082E2LogP3 := by
  have hBridge1 : q11EdgeS003G024082E2LogP3 = N3.frac (37855524765506460460910352956741951552630801802870671842814891569) (96337270963617926906339299065444887633782827348554972209989237252748908081) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP2 = N3.frac (11274211573515544134583129358128600658207521) (21015007999406069825019469929400281836424448697121) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (21015007999406069825019469929400281836424448697121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96337270963617926906339299065444887633782827348554972209989237252748908081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11274211573515544134583129358128600658207521 : Int) * (3357709274716252758289 : Int) * (96337270963617926906339299065444887633782827348554972209989237252748908081 : Int) = (37855524765506460460910352956741951552630801802870671842814891569 : Int) * 21015007999406069825019469929400281836424448697121 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP2 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (37855524765506460460910352956741951552630801802870671842814891569) (96337270963617926906339299065444887633782827348554972209989237252748908081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96337270963617926906339299065444887633782827348554972209989237252748908081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96337270963617926906339299065444887633782827348554972209989237252748908081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37855524765506460460910352956741951552630801802870671842814891569 : Int) * 96337270963617926906339299065444887633782827348554972209989237252748908081 = (37855524765506460460910352956741951552630801802870671842814891569 : Int) * 96337270963617926906339299065444887633782827348554972209989237252748908081 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP2 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 2 q11EdgeS003G024082E2LogP2 q11EdgeS003G024082E2LogP3 q11EdgeS003G024082E2LogP2_exact hBridge19
theorem q11EdgeS003G024082E2LogP4_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082E2LogP4 := by
  have hBridge1 : q11EdgeS003G024082E2LogP4 = N3.frac (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441) (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP3 = N3.frac (37855524765506460460910352956741951552630801802870671842814891569) (96337270963617926906339299065444887633782827348554972209989237252748908081) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (96337270963617926906339299065444887633782827348554972209989237252748908081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37855524765506460460910352956741951552630801802870671842814891569 : Int) * (3357709274716252758289 : Int) * (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 : Int) = (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441 : Int) * 96337270963617926906339299065444887633782827348554972209989237252748908081 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP3 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441) (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441 : Int) * 441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 = (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441 : Int) * 441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP3 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 3 q11EdgeS003G024082E2LogP3 q11EdgeS003G024082E2LogP4 q11EdgeS003G024082E2LogP3_exact hBridge19
theorem q11EdgeS003G024082E2LogP5_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082E2LogP5 := by
  have hBridge1 : q11EdgeS003G024082E2LogP5 = N3.frac (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449) (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP4 = N3.frac (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441) (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127107846604391841626284558834642130122350111809927392614998024432294443638340700965441 : Int) * (3357709274716252758289 : Int) * (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 : Int) = (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449 : Int) * 441630561215101105243038274496965119057277446537011847517111377756215505852540960284799714393688641 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP4 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449) (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449 : Int) * 2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 = (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449 : Int) * 2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP4 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 4 q11EdgeS003G024082E2LogP4 q11EdgeS003G024082E2LogP5 q11EdgeS003G024082E2LogP4_exact hBridge19
theorem q11EdgeS003G024082E2LogP6_exact : (q11EdgeS003G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082E2LogP6 := by
  have hBridge1 : q11EdgeS003G024082E2LogP6 = N3.frac (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761) (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561) := rfl
  have hBridge2 : q11EdgeS003G024082E2LogP5 = N3.frac (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449) (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801) := rfl
  have hBridge3 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hInt4 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge8 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge10 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge9.trans hBridge8
  have hInt11 : (2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426791195432777241489085664508271275571051654245469852080846027181303822133043582188292175021464841515290449 : Int) * (3357709274716252758289 : Int) * (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 : Int) = (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761 : Int) * 2024528519941380830679567286478374991037160486359311205125926279251265645670103395208369246444510818996019748126735838334801 * 4584212909475962573119761 := rfl
  have hBridge15 : (q11EdgeS003G024082E2LogP5 * (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761) (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761 : Int) * 9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 = (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761 : Int) * 9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 := rfl
  have hBridge19 : (q11EdgeS003G024082E2LogP5 * (q11EdgeS003G024082E2LogY ^ 2)) = q11EdgeS003G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2LogY ^ 2) 5 q11EdgeS003G024082E2LogP5 q11EdgeS003G024082E2LogP6 q11EdgeS003G024082E2LogP5_exact hBridge19
def q11EdgeS003G024082E2LogPositive : QI := ⟨((-1583775283947 : Rat) / 1099511627776), ((-1583775283945 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082E2LogPositive_exact : logPos q11EdgeS003G024082E2LogArgument q11EdgeS003G024082E2LogK = q11EdgeS003G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082E2LogArgument q11EdgeS003G024082E2LogK q11EdgeS003G024082E2LogDown q11EdgeS003G024082E2LogUp q11EdgeS003G024082E2LogY q11EdgeS003G024082E2LogH0 q11EdgeS003G024082E2LogP6 q11EdgeS003G024082E2LogPositive
    q11EdgeS003G024082E2LogDown_exact q11EdgeS003G024082E2LogUp_exact q11EdgeS003G024082E2LogY_exact q11EdgeS003G024082E2LogH0_exact q11EdgeS003G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2LogDown = N3.frac (1041565883543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082E2LogUp = N3.frac (130195735443) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G024082E2LogY = N3.frac (-57945744233) (2141077511319) := rfl
  have hBridge7 : q11EdgeS003G024082E2LogH0 = N3.frac (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164) (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795) := rfl
  have hBridge8 : q11EdgeS003G024082E2LogP6 = N3.frac (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761) (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041565883543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041565883542 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141077511319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141077511318 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57945744233 : Int) * 1 < (0 : Int) * 2141077511319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57945744232 rfl
  have hBridge16 : q11EdgeS003G024082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082E2LogY) = N3.frac (57945744233) (2141077511319) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57945744233) (2141077511319))
  have hInt18 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57945744233 : Int) * (259877955040667009713932658051618031392932210814576101261348982719421157937975737084118606903611379547073353640348981787396164 : Int) * (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) = (-15058821514581563658604468300044906558905814611768663352004436841214315219682639738835990001872933083262999933733221567514433302189322212 : Int) * 2141077511319 * 259814493392477206603877801764724790516435595749444937991160539170579091194329935718407386627045555104489201009597765919632795 := rfl
  have hBridge22 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0) = N3.frac (-15058821514581563658604468300044906558905814611768663352004436841214315219682639738835990001872933083262999933733221567514433302189322212) (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15058821514581563658604468300044906558905814611768663352004436841214315219682639738835990001872933083262999933733221567514433302189322212 : Int) * (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) = (-30117643029163127317208936600089813117811629223537326704008873682428630439365279477671980003745866166525999867466443135028866604378644424 : Int) * 1 * 556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) = N3.frac (-30117643029163127317208936600089813117811629223537326704008873682428630439365279477671980003745866166525999867466443135028866604378644424) (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19871061564410117458203999889455296461856274747132143666616166342894617991750257136948837852576857694516645725231602477249680879965613165866560295313161691387959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57945744233 : Int) * (1433040755271872958266226863796137368585387557375889765773079021868418716181083228253940563564217188342190293927487048465227281761 : Int) * (19871061564410117458203999889455296461856274747132143666616166342894617991750257136948837852576857694516645725231602477249680879965613165866560295313161691387959 : Int) = (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 2141077511319 * 9280869776717541730992056586628091677117201527661908349889728760632334957586942907027994590540037399017066129440634894398327248906658930137787102561 := rfl
  have hBridge32 : ((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) = N3.frac (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313) (19871061564410117458203999889455296461856274747132143666616166342894617991750257136948837852576857694516645725231602477249680879965613165866560295313161691387959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141077511319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57945744233 : Int) * (-57945744233 : Int) * (4584212909475962573119761 : Int) = (3357709274716252758289 : Int) * 2141077511319 * 2141077511319 := rfl
  have hBridge37 : (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) = N3.frac (3357709274716252758289) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082E2LogY ^ 2) = (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogY) := pow_two q11EdgeS003G024082E2LogY
  have hBridge39 : (q11EdgeS003G024082E2LogY ^ 2) = N3.frac (3357709274716252758289) (4584212909475962573119761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4584212909475962573119761 - (3357709274716252758289 : Int) * 1) * (4584212909475962573119761 : Int) = (4580855200201246320361472 : Int) * 1 * 4584212909475962573119761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2)) = N3.frac (4580855200201246320361472) (4584212909475962573119761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19871061564410117458203999889455296461856274747132143666616166342894617991750257136948837852576857694516645725231602477249680879965613165866560295313161691387959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4584212909475962573119761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19856506994404139127280499797228167407414842330571168459633980533322472855771738730180021321329047297995345101533661820971253238981103959229474099486462960467968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4580855200201246320361472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 4584212909475962573119761 * (19856506994404139127280499797228167407414842330571168459633980533322472855771738730180021321329047297995345101533661820971253238981103959229474099486462960467968 : Int) = (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 19871061564410117458203999889455296461856274747132143666616166342894617991750257136948837852576857694516645725231602477249680879965613165866560295313161691387959 * (4580855200201246320361472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))) = N3.frac (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313) (19856506994404139127280499797228167407414842330571168459633980533322472855771738730180021321329047297995345101533661820971253238981103959229474099486462960467968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19856506994404139127280499797228167407414842330571168459633980533322472855771738730180021321329047297995345101533661820971253238981103959229474099486462960467968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * (9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 : Int) = (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 1 * 19856506994404139127280499797228167407414842330571168459633980533322472855771738730180021321329047297995345101533661820971253238981103959229474099486462960467968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2)))) = N3.frac (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313) (9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G024082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G024082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G024082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G024082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((130195735443 : Int) * 1099511627776 - (1041565883543 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041565883543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041565883543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041565883543 : Int) = (1 : Int) * 1099511627776 * (1041565883543 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) / q11EdgeS003G024082E2LogDown) = N3.frac (1) (1041565883543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30117643029163127317208936600089813117811629223537326704008873682428630439365279477671980003745866166525999867466443135028866604378644424 : Int) * 9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 - (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605) * (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) = (-206946842531920092417286901172436651286011812472923471596033558034249819605186056071028895353501805324538957890044548985411317046072207224290648095512357312058697 : Int) * 556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 * 9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) = N3.frac (-206946842531920092417286901172436651286011812472923471596033558034249819605186056071028895353501805324538957890044548985411317046072207224290648095512357312058697) (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-206946842531920092417286901172436651286011812472923471596033558034249819605186056071028895353501805324538957890044548985411317046072207224290648095512357312058697 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) * (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Int) = (-525082335522064615117540241059311190685734614710034261464730022435504334306710128096473004436140197738853987060644794954673958140522871662771549202729524602056126115824791705849 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogK : Rat) * L2.hi)) = N3.frac (-525082335522064615117540241059311190685734614710034261464730022435504334306710128096473004436140197738853987060644794954673958140522871662771549202729524602056126115824791705849) (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30117643029163127317208936600089813117811629223537326704008873682428630439365279477671980003745866166525999867466443135028866604378644424 : Int) * 9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 + (83038613080449096818563864971484703413382516420883921008289114518085204707979267257288799070676008066538948054937257558786135263136731834313 : Int) * 556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605) * (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) = (-206946842531920092353347169100490846735717636444880249967729020390169200428803437892103287728357769536426582605624022774176327043770518904025323942897073799637687 : Int) * 556282968917371867031863675657205380841873538113766702509736282427941696998412686171748933737621338740760615502340326888429698080936106605 * 9928253497202069563640249898614083703707421165285584229816990266661236427885869365090010660664523648997672550766830910485626619490551979614737049743231480233984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) = N3.frac (-206946842531920092353347169100490846735717636444880249967729020390169200428803437892103287728357769536426582605624022774176327043770518904025323942897073799637687) (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041565883543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-206946842531920092353347169100490846735717636444880249967729020390169200428803437892103287728357769536426582605624022774176327043770518904025323942897073799637687 : Int) * 1041565883543 + (1 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) * (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) = (-206946842528250254797396735776706170777632954075644683692810972367662071922518439647951596693192319640194716194529026807588347807242767233160262251094381309274807 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 * 1041565883543 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) / q11EdgeS003G024082E2LogDown)) = N3.frac (-206946842528250254797396735776706170777632954075644683692810972367662071922518439647951596693192319640194716194529026807588347807242767233160262251094381309274807) (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-206946842528250254797396735776706170777632954075644683692810972367662071922518439647951596693192319640194716194529026807588347807242767233160262251094381309274807 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840) * (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Int) = (-525082335521714632128464111089850124051329302093761179460652368554063442321806153665587074307109817003889277787857013679158289547791405389253528731020683180252915139386051143431 : Int) * 3822377596422796782001496210966422225927357148634949928479541252664576024736059705559654104355841604864103932045229900536966248503862512151673764151144119890083840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) / q11EdgeS003G024082E2LogDown)) + ((q11EdgeS003G024082E2LogK : Rat) * L2.lo)) = N3.frac (-525082335521714632128464111089850124051329302093761179460652368554063442321806153665587074307109817003889277787857013679158289547791405389253528731020683180252915139386051143431) (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1583775283947 : Int) * 364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 ≤ (-525082335522064615117540241059311190685734614710034261464730022435504334306710128096473004436140197738853987060644794954673958140522871662771549202729524602056126115824791705849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134130266906573855316359138962945271023911235643472762445212854064128021555164578911774623429332756085016112111181947734260848577635128373077362503548667924738958685822229938176 rfl
  have hInt115 : (-525082335522064615117540241059311190685734614710034261464730022435504334306710128096473004436140197738853987060644794954673958140522871662771549202729524602056126115824791705849 : Int) * 1099511627776 < ((-1583775283947 : Int)+1) * 364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230400067224933711326544781302864954074446646726040742391779529193220613616349904116604254625843178216751612121036785150810548107379835935820968580811847659261041314177770061823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogK : Rat) * L2.hi))) = N3.frac (-1583775283947) 1099511627776 := root129_rdn_cert (-1583775283947 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1583775283945 : Int)-1) * 364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 < (-525082335521714632128464111089850124051329302093761179460652368554063442321806153665587074307109817003889277787857013679158289547791405389253528731020683180252915139386051143431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154410298788071977782129763349322206386119014109712746298420133457939931938922341829391379832235552220742999524649523036323136343663694982058619437090870188448978017395140460543 rfl
  have hInt119 : (-525082335521714632128464111089850124051329302093761179460652368554063442321806153665587074307109817003889277787857013679158289547791405389253528731020683180252915139386051143431 : Int) * 1099511627776 ≤ (-1583775283945 : Int) * 364530334131507566642903920265810225098357882369513504836992383257348635171514483028378878055175934301767724232218732885071396685014964308898331084360515584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210120035343435588860774156916488018712238868259800758538572249799408703232592141198987498222940382081024724707569209848748260341351269326839711647269645395551021982604859539456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) / q11EdgeS003G024082E2LogDown)) + ((q11EdgeS003G024082E2LogK : Rat) * L2.lo))) = N3.frac (-1583775283945) 1099511627776 := root129_rup_cert (-1583775283945 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082E2LogPositive.lo = N3.frac (-1583775283947) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082E2LogPositive.hi = N3.frac (-1583775283945) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1583775283947 : Int) * 1099511627776 = (-1583775283947 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogK : Rat) * L2.hi))) = q11EdgeS003G024082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1583775283945 : Int) * 1099511627776 = (-1583775283945 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082E2LogY * q11EdgeS003G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E2LogY) * q11EdgeS003G024082E2LogP6) / ((1 : Rat) - (q11EdgeS003G024082E2LogY ^ 2))))) + ((q11EdgeS003G024082E2LogUp - q11EdgeS003G024082E2LogDown) / q11EdgeS003G024082E2LogDown)) + ((q11EdgeS003G024082E2LogK : Rat) * L2.lo))) = q11EdgeS003G024082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082E2LogValue : QI := ⟨((-1583775283947 : Rat) / 1099511627776), ((-1583775283945 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082E2LogValue_exact : logI q11EdgeS003G024082E2LogArgument = q11EdgeS003G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082E2LogArgument q11EdgeS003G024082E2LogK q11EdgeS003G024082E2LogPositive q11EdgeS003G024082E2LogValue q11EdgeS003G024082E2LogK_exact q11EdgeS003G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2LogArgument = N3.frac (6195419057721919923856640155396633001707601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (6195419057721919923856640155396633001707601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6195419057721919923856640155396633001707600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082E2LogPositive.lo = N3.frac (-1583775283947) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082E2LogPositive.hi = N3.frac (-1583775283945) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082E2LogValue.lo = N3.frac (-1583775283947) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082E2LogValue.hi = N3.frac (-1583775283945) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1583775283947 : Int) * 1099511627776 = (-1583775283947 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082E2LogPositive.lo = q11EdgeS003G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1583775283945 : Int) * 1099511627776 = (-1583775283945 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082E2LogPositive.hi = q11EdgeS003G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082E2AtanMagnitude : Rat := ((1785328654839449633801 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082E2AtanReduced : Rat := ((1734364624850000000000 : Rat) / 1785328654839449633801)
def q11EdgeS003G024082E2AtanRatio : Rat := ((1581472534881651098597 : Rat) / 12344408493907798535204)
def q11EdgeS003G024082E2AtanDown : Rat := ((70430569515 : Rat) / 549755813888)
def q11EdgeS003G024082E2AtanUp : Rat := ((140861139031 : Rat) / 1099511627776)
def q11EdgeS003G024082E2AtanIndex : Nat := 3
theorem q11EdgeS003G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082E2AtanArgument = q11EdgeS003G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082E2AtanArgument = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (1785328654839449633801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785328654839449633801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082E2AtanMagnitude = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1785328654839449633801 : Int) * 1734364624850000000000 = (1785328654839449633801 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082E2AtanArgument = q11EdgeS003G024082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082E2AtanMagnitude = q11EdgeS003G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G024082E2AtanMagnitude = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (1785328654839449633801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50964029989449633800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (1785328654839449633801 : Int) = (1734364624850000000000 : Int) * 1 * (1785328654839449633801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082E2AtanMagnitude) = N3.frac (1734364624850000000000) (1785328654839449633801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082E2AtanReduced = N3.frac (1734364624850000000000) (1785328654839449633801) := rfl
  have hInt14 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 1785328654839449633801 = (1734364624850000000000 : Int) * 1785328654839449633801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082E2AtanMagnitude) = q11EdgeS003G024082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082E2AtanIndex_exact : atIdx q11EdgeS003G024082E2AtanReduced = q11EdgeS003G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G024082E2AtanReduced = N3.frac (1734364624850000000000) (1785328654839449633801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1785328654839449633801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785328654839449633800 rfl
  have hInt12 : (1 : Int) * 1785328654839449633801 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12089588343960550366199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1785328654839449633801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785328654839449633800 rfl
  have hInt24 : (3 : Int) * 1785328654839449633801 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8518931034281651098597 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1785328654839449633801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785328654839449633800 rfl
  have hInt36 : (5 : Int) * 1785328654839449633801 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4948273724602751830995 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G024082E2AtanIndex]
theorem q11EdgeS003G024082E2AtanRatio_exact : (q11EdgeS003G024082E2AtanReduced - (q11EdgeS003G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082E2AtanReduced * ((q11EdgeS003G024082E2AtanIndex : Rat) / 4)) = q11EdgeS003G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G024082E2AtanReduced = N3.frac (1734364624850000000000) (1785328654839449633801) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G024082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G024082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G024082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7141314619357798535204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (3 : Int) * 1785328654839449633801) * (7141314619357798535204 : Int) = (1581472534881651098597 : Int) * 1785328654839449633801 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082E2AtanReduced - ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1581472534881651098597) (7141314619357798535204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (3 : Int) * (1785328654839449633801 : Int) = (1300773468637500000000 : Int) * 1785328654839449633801 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082E2AtanReduced * ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1300773468637500000000) (1785328654839449633801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1785328654839449633801 + (1300773468637500000000 : Int) * 1) * (1785328654839449633801 : Int) = (3086102123476949633801 : Int) * 1 * 1785328654839449633801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082E2AtanReduced * ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3086102123476949633801) (1785328654839449633801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7141314619357798535204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1785328654839449633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12344408493907798535204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3086102123476949633801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1581472534881651098597 : Int) * 1785328654839449633801 * (12344408493907798535204 : Int) = (1581472534881651098597 : Int) * 7141314619357798535204 * (3086102123476949633801 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082E2AtanReduced - ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082E2AtanReduced * ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1581472534881651098597) (12344408493907798535204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082E2AtanRatio = N3.frac (1581472534881651098597) (12344408493907798535204) := rfl
  have hInt35 : (12344408493907798535204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12344408493907798535204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1581472534881651098597 : Int) * 12344408493907798535204 = (1581472534881651098597 : Int) * 12344408493907798535204 := rfl
  have hBridge38 : ((q11EdgeS003G024082E2AtanReduced - ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082E2AtanReduced * ((q11EdgeS003G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082E2AtanDown_exact : rdn q11EdgeS003G024082E2AtanRatio = q11EdgeS003G024082E2AtanDown := by
  have hBridge1 : q11EdgeS003G024082E2AtanRatio = N3.frac (1581472534881651098597) (12344408493907798535204) := rfl
  have hInt2 : 0 < (12344408493907798535204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (140861139030 : Int) * 12344408493907798535204 ≤ (1581472534881651098597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7301821464285146418152 rfl
  have hInt4 : (1581472534881651098597 : Int) * 1099511627776 < ((140861139030 : Int)+1) * 12344408493907798535204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042587029622652117051 rfl
  have hBridge5 : (rdn q11EdgeS003G024082E2AtanRatio) = N3.frac (140861139030) 1099511627776 := root129_rdn_cert (140861139030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (140861139030 : Int) * 549755813888 = (70430569515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082E2AtanRatio) = q11EdgeS003G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082E2AtanUp_exact : rup q11EdgeS003G024082E2AtanRatio = q11EdgeS003G024082E2AtanUp := by
  have hBridge1 : q11EdgeS003G024082E2AtanRatio = N3.frac (1581472534881651098597) (12344408493907798535204) := rfl
  have hInt2 : 0 < (12344408493907798535204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((140861139031 : Int)-1) * 12344408493907798535204 < (1581472534881651098597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7301821464285146418151 rfl
  have hInt4 : (1581472534881651098597 : Int) * 1099511627776 ≤ (140861139031 : Int) * 12344408493907798535204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5042587029622652117052 rfl
  have hBridge5 : (rup q11EdgeS003G024082E2AtanRatio) = N3.frac (140861139031) 1099511627776 := root129_rup_cert (140861139031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082E2AtanUp = N3.frac (140861139031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (140861139031 : Int) * 1099511627776 = (140861139031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082E2AtanRatio) = q11EdgeS003G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082E2AtanH0 : Rat := ((193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G024082E2AtanH1 : Rat := ((636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G024082E2AtanH2 : Rat := ((2101130791699492486746333123126567778952324115434981932534223441275728293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G024082E2AtanH3 : Rat := ((992128056775925872691897207316698030168608160471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G024082E2AtanH4 : Rat := ((3279901817840365004424959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082E2AtanP1 : Rat := ((4960465122207247335225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G024082E2AtanP2 : Rat := ((24606214228634561240065060502857863525800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G024082E2AtanP3 : Rat := ((122058267470701447043975793342586768638015638150960152565889515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G024082E2AtanP4 : Rat := ((605465778665457935612055098749596899647216419646982751253558087057726579595047250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G024082E2AtanP5 : Rat := ((3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G024082E2AtanP6 : Rat := ((14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G024082E2AtanH6_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 6 0 = q11EdgeS003G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082E2AtanH5_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 5 1 = q11EdgeS003G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4960465122207247335225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH6)) = q11EdgeS003G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 5 0 q11EdgeS003G024082E2AtanH6 q11EdgeS003G024082E2AtanH5 q11EdgeS003G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7ac7dd9b3c57ee2 : q11EdgeS003G024082E2AtanH4 = N3.frac (3279901817840365004424959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanH4_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 4 2 = q11EdgeS003G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH4 = N3.frac (3279901817840365004424959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c7ac7dd9b3c57ee2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4960465122207247335225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4960465122207247335225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH5) = N3.frac (-4960465122207247335225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4960465122207247335225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3279901817840365004424959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH5)) = N3.frac (3279901817840365004424959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3279901817840365004424959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3279901817840365004424959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH5)) = q11EdgeS003G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 4 1 q11EdgeS003G024082E2AtanH5 q11EdgeS003G024082E2AtanH4 q11EdgeS003G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf833a6e01d23c1e : q11EdgeS003G024082E2AtanH3 = N3.frac (992128056775925872691897207316698030168608160471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanH3_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 3 3 = q11EdgeS003G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH3 = N3.frac (992128056775925872691897207316698030168608160471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf833a6e01d23c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH4 = N3.frac (3279901817840365004424959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c7ac7dd9b3c57ee2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4960465122207247335225 : Int) * (3279901817840365004424959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1807759841295697653305159310820935120692208975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH4) = N3.frac (-1807759841295697653305159310820935120692208975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1807759841295697653305159310820935120692208975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (992128056775925872691897207316698030168608160471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH4)) = N3.frac (992128056775925872691897207316698030168608160471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (992128056775925872691897207316698030168608160471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (992128056775925872691897207316698030168608160471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH4)) = q11EdgeS003G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 3 2 q11EdgeS003G024082E2AtanH4 q11EdgeS003G024082E2AtanH3 q11EdgeS003G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af461e4f628f2071 : q11EdgeS003G024082E2AtanH2 = N3.frac (2101130791699492486746333123126567778952324115434981932534223441275728293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanH2_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 2 4 = q11EdgeS003G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH2 = N3.frac (2101130791699492486746333123126567778952324115434981932534223441275728293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af461e4f628f2071
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH3 = N3.frac (992128056775925872691897207316698030168608160471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf833a6e01d23c1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4960465122207247335225 : Int) * (992128056775925872691897207316698030168608160471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4921416622400231956714336490951212080523489598699425291166803930890975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH3) = N3.frac (-4921416622400231956714336490951212080523489598699425291166803930890975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4921416622400231956714336490951212080523489598699425291166803930890975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2101130791699492486746333123126567778952324115434981932534223441275728293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH3)) = N3.frac (2101130791699492486746333123126567778952324115434981932534223441275728293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2101130791699492486746333123126567778952324115434981932534223441275728293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2101130791699492486746333123126567778952324115434981932534223441275728293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH3)) = q11EdgeS003G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 2 3 q11EdgeS003G024082E2AtanH3 q11EdgeS003G024082E2AtanH2 q11EdgeS003G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f2d535b16fdb574 : q11EdgeS003G024082E2AtanH1 = N3.frac (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanH1_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 1 5 = q11EdgeS003G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH1 = N3.frac (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f2d535b16fdb574
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH2 = N3.frac (2101130791699492486746333123126567778952324115434981932534223441275728293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af461e4f628f2071
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4960465122207247335225 : Int) * (2101130791699492486746333123126567778952324115434981932534223441275728293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-2084517201884206668629029417105151445874028493608589150056115549813360784378844141839077604185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH2) = N3.frac (-2084517201884206668629029417105151445874028493608589150056115549813360784378844141839077604185) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-2084517201884206668629029417105151445874028493608589150056115549813360784378844141839077604185 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH2)) = N3.frac (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH2)) = q11EdgeS003G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 1 4 q11EdgeS003G024082E2AtanH2 q11EdgeS003G024082E2AtanH1 q11EdgeS003G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44a7c9a1bf990919 : q11EdgeS003G024082E2AtanH0 = N3.frac (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanH0_exact : hsum (-q11EdgeS003G024082E2AtanDown ^ 2) 0 6 = q11EdgeS003G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge8 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (-4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E2AtanH0 = N3.frac (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44a7c9a1bf990919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E2AtanH1 = N3.frac (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f2d535b16fdb574
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4960465122207247335225 : Int) * (636211299042433615714490534307495142632722634134261198510465261953336944541821758011076832398837 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-1051967986418052348372887122162421308622583563859410799086649847392510056576171920335835628230463667136835637546377775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH1) = N3.frac (-1051967986418052348372887122162421308622583563859410799086649847392510056576171920335835628230463667136835637546377775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-1051967986418052348372887122162421308622583563859410799086649847392510056576171920335835628230463667136835637546377775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH1)) = N3.frac (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082E2AtanDown ^ 2)) * q11EdgeS003G024082E2AtanH1)) = q11EdgeS003G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E2AtanDown ^ 2) 0 5 q11EdgeS003G024082E2AtanH1 q11EdgeS003G024082E2AtanH0 q11EdgeS003G024082E2AtanH1_exact hBridge33
theorem q11EdgeS003G024082E2AtanP0_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9448f9d8da1a0842 : q11EdgeS003G024082E2AtanP1 = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP1_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP1 = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9448f9d8da1a0842
  have hBridge2 : q11EdgeS003G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP0 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4960465122207247335225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4960465122207247335225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP0 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 0 q11EdgeS003G024082E2AtanP0 q11EdgeS003G024082E2AtanP1 q11EdgeS003G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_891d674fd03f2551 : q11EdgeS003G024082E2AtanP2 = N3.frac (24606214228634561240065060502857863525800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP2_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP2 = N3.frac (24606214228634561240065060502857863525800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_891d674fd03f2551
  have hBridge2 : q11EdgeS003G024082E2AtanP1 = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9448f9d8da1a0842
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4960465122207247335225 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (24606214228634561240065060502857863525800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP1 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (24606214228634561240065060502857863525800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24606214228634561240065060502857863525800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (24606214228634561240065060502857863525800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP1 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 1 q11EdgeS003G024082E2AtanP1 q11EdgeS003G024082E2AtanP2 q11EdgeS003G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ec795343a73a760 : q11EdgeS003G024082E2AtanP3 = N3.frac (122058267470701447043975793342586768638015638150960152565889515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP3_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP3 = N3.frac (122058267470701447043975793342586768638015638150960152565889515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ec795343a73a760
  have hBridge2 : q11EdgeS003G024082E2AtanP2 = N3.frac (24606214228634561240065060502857863525800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_891d674fd03f2551
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24606214228634561240065060502857863525800625 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (122058267470701447043975793342586768638015638150960152565889515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP2 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (122058267470701447043975793342586768638015638150960152565889515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122058267470701447043975793342586768638015638150960152565889515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (122058267470701447043975793342586768638015638150960152565889515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP2 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 2 q11EdgeS003G024082E2AtanP2 q11EdgeS003G024082E2AtanP3 q11EdgeS003G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78dd2bb0b02aef2c : q11EdgeS003G024082E2AtanP4 = N3.frac (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP4_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP4 = N3.frac (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78dd2bb0b02aef2c
  have hBridge2 : q11EdgeS003G024082E2AtanP3 = N3.frac (122058267470701447043975793342586768638015638150960152565889515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ec795343a73a760
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122058267470701447043975793342586768638015638150960152565889515625 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP3 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP3 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 3 q11EdgeS003G024082E2AtanP3 q11EdgeS003G024082E2AtanP4 q11EdgeS003G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42fea9326374f027 : q11EdgeS003G024082E2AtanP5 = N3.frac (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP5_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP5 = N3.frac (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_42fea9326374f027
  have hBridge2 : q11EdgeS003G024082E2AtanP4 = N3.frac (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78dd2bb0b02aef2c
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605465778665457935612055098749596899647216419646982751253558087057726579595047250390625 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP4 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP4 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 4 q11EdgeS003G024082E2AtanP4 q11EdgeS003G024082E2AtanP5 q11EdgeS003G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8678a299fbf3850 : q11EdgeS003G024082E2AtanP6 = N3.frac (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanP6_exact : (q11EdgeS003G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G024082E2AtanP6 = N3.frac (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8678a299fbf3850
  have hBridge2 : q11EdgeS003G024082E2AtanP5 = N3.frac (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_42fea9326374f027
  have hBridge3 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70430569515 : Int) * (70430569515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4960465122207247335225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E2AtanDown ^ 2) = (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanDown) := pow_two q11EdgeS003G024082E2AtanDown
  have hBridge10 : (q11EdgeS003G024082E2AtanDown ^ 2) = N3.frac (4960465122207247335225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3003391877760056964960066853999569280861079341039380835689579179659731240536051163872423590532670371572265625 : Int) * (4960465122207247335225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E2AtanP5 * (q11EdgeS003G024082E2AtanDown ^ 2)) = N3.frac (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E2AtanP5 * (q11EdgeS003G024082E2AtanDown ^ 2)) = q11EdgeS003G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E2AtanDown ^ 2) 5 q11EdgeS003G024082E2AtanP5 q11EdgeS003G024082E2AtanP6 q11EdgeS003G024082E2AtanP5_exact hBridge19
def q11EdgeS003G024082E2AtanSeries : QI := ⟨((53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465 : Rat) / (1001 * 2 ^ 507)), ((53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G024082E2AtanShifted : QI := ⟨((154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853 : Rat) / (477313995361328125 * 2 ^ 507)), ((154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G024082E2AtanPositive : QI := ⟨((159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Rat) / (477313995361328125 * 2 ^ 507)), ((159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G024082E2AtanValue : QI := ⟨((219868469091 : Rat) / 274877906944), ((439736938183 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a5510fe2b406ef7 : q11EdgeS003G024082E2AtanSeries.lo = N3.frac (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9addcbddb513e3db : q11EdgeS003G024082E2AtanSeries.hi = N3.frac (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanSeries_exact : atser q11EdgeS003G024082E2AtanRatio = q11EdgeS003G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082E2AtanRatio q11EdgeS003G024082E2AtanDown q11EdgeS003G024082E2AtanUp q11EdgeS003G024082E2AtanH0 q11EdgeS003G024082E2AtanP6 q11EdgeS003G024082E2AtanSeries
    q11EdgeS003G024082E2AtanDown_exact q11EdgeS003G024082E2AtanUp_exact q11EdgeS003G024082E2AtanH0_exact q11EdgeS003G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2AtanDown = N3.frac (70430569515) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082E2AtanUp = N3.frac (140861139031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082E2AtanH0 = N3.frac (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44a7c9a1bf990919
  have hBridge7 : q11EdgeS003G024082E2AtanP6 = N3.frac (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b8678a299fbf3850
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (70430569515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70430569515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (70430569515 : Int) * (193121118549413941209738222491345307522810371560994310380562540048730406833362081972713668475842400610758227098685611473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (13601630364809054548882591074129232167354348322389588839777696081707078405971339135544338360778482294400485770532133723979408045595 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) = N3.frac (13601630364809054548882591074129232167354348322389588839777696081707078405971339135544338360778482294400485770532133723979408045595) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70430569515 : Int) * (14898220657949295022719768499985304674763266065256820150761080999540067506858995203837443782704140360707326408143693894297119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) = N3.frac (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat)) = N3.frac (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((13601630364809054548882591074129232167354348322389588839777696081707078405971339135544338360778482294400485770532133723979408045595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) - ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat))) = N3.frac (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((13601630364809054548882591074129232167354348322389588839777696081707078405971339135544338360778482294400485770532133723979408045595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1049290165699506860442908159702922277374368676777510997956031095494652407569625201006924679097648512353114527158559694931174311698026123046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (53440926944914840501198859929139019544963616948718614966581503811790697022705379475153788330381874918072456232887836707831316055976605533640145856216917215 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) + ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat))) = N3.frac (53440926944914840501198859929139019544963616948718614966581503811790697022705379475153788330381874918072456232887836707831316055976605533640145856216917215) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((140861139031 : Int) * 549755813888 - (70430569515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G024082E2AtanUp - q11EdgeS003G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((53440926944914840501198859929139019544963616948718614966581503811790697022705379475153788330381874918072456232887836707831316055976605533640145856216917215 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) + ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G024082E2AtanUp - q11EdgeS003G024082E2AtanDown)) = N3.frac (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082E2AtanSeries.lo = N3.frac (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a5510fe2b406ef7
  have hBridge52 : q11EdgeS003G024082E2AtanSeries.hi = N3.frac (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9addcbddb513e3db
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) - ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat))) = q11EdgeS003G024082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanH0) + ((q11EdgeS003G024082E2AtanDown * q11EdgeS003G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G024082E2AtanUp - q11EdgeS003G024082E2AtanDown)) = q11EdgeS003G024082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d621eae8539447b : q11EdgeS003G024082E2AtanShifted.lo = N3.frac (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b14490cc10f39c7f : q11EdgeS003G024082E2AtanShifted.hi = N3.frac (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanShifted_exact : atanS q11EdgeS003G024082E2AtanReduced = q11EdgeS003G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082E2AtanReduced q11EdgeS003G024082E2AtanRatio q11EdgeS003G024082E2AtanIndex q11EdgeS003G024082E2AtanSeries q11EdgeS003G024082E2AtanShifted
    q11EdgeS003G024082E2AtanIndex_exact q11EdgeS003G024082E2AtanRatio_exact q11EdgeS003G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082E2AtanSeries.lo = N3.frac (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a5510fe2b406ef7
  have hBridge9 : q11EdgeS003G024082E2AtanSeries.hi = N3.frac (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9addcbddb513e3db
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (53440926944753249815681135872630811688369366918002962190357767118105468233999203004388066049426808517491418361985457070648897862957204689638649833267698465 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G024082E2AtanSeries.lo) = N3.frac (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (53440926945296294395103438569716775749434193056147124090215248455590747818186946505251271897977141813722670522820818489820150043954918939848027640102610143 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G024082E2AtanSeries.hi) = N3.frac (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082E2AtanShifted.lo = N3.frac (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d621eae8539447b
  have hBridge21 : q11EdgeS003G024082E2AtanShifted.hi = N3.frac (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b14490cc10f39c7f
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G024082E2AtanSeries.lo) = q11EdgeS003G024082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G024082E2AtanSeries.hi) = q11EdgeS003G024082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_557a9d5367cea276 : q11EdgeS003G024082E2AtanPositive.lo = N3.frac (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92d5d8c7bad8abd2 : q11EdgeS003G024082E2AtanPositive.hi = N3.frac (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E2AtanPositive_exact : atanP q11EdgeS003G024082E2AtanMagnitude = q11EdgeS003G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082E2AtanMagnitude q11EdgeS003G024082E2AtanReduced q11EdgeS003G024082E2AtanShifted q11EdgeS003G024082E2AtanPositive
    q11EdgeS003G024082E2AtanReduced_exact q11EdgeS003G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2AtanMagnitude = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (1785328654839449633801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50964029989449633800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082E2AtanShifted.lo = N3.frac (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d621eae8539447b
  have hBridge24 : q11EdgeS003G024082E2AtanShifted.hi = N3.frac (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b14490cc10f39c7f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (154177499874298858269985701993978822217121898380899116159763587656186919739454434033427496027018326451962690978748460379539563501480251938500646938082935793429929256917867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082E2AtanShifted.hi) = N3.frac (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (154177499874039914435756368264762017270896791136589076389621654572862160547209590237043339189738018950360834846610735089709030955407477877780371633535805741988194524488853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082E2AtanShifted.lo) = N3.frac (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082E2AtanPositive.lo = N3.frac (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_557a9d5367cea276
  have hBridge46 : q11EdgeS003G024082E2AtanPositive.hi = N3.frac (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92d5d8c7bad8abd2
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082E2AtanShifted.hi) = q11EdgeS003G024082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082E2AtanShifted.lo) = q11EdgeS003G024082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082E2AtanValue_exact : atanI q11EdgeS003G024082E2AtanArgument = q11EdgeS003G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082E2AtanArgument q11EdgeS003G024082E2AtanMagnitude q11EdgeS003G024082E2AtanPositive q11EdgeS003G024082E2AtanValue
    q11EdgeS003G024082E2AtanMagnitude_exact q11EdgeS003G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2AtanArgument = N3.frac (1785328654839449633801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (1785328654839449633801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785328654839449633801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082E2AtanPositive.lo = N3.frac (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_557a9d5367cea276
  have hBridge10 : q11EdgeS003G024082E2AtanPositive.hi = N3.frac (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92d5d8c7bad8abd2
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (879473876364 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46656044986426473785166252824071285959834644709067090942335554651431221385594147890729783597243619015953020723127750244905188124755234448532184886363055275377314578300928 rfl
  have hInt13 : (159968726504559878301913286556712888624477396512925842578948737738135687061010811905816833775768774127012417880814434238654734668275228956235461080290205267543987297608853 : Int) * 1099511627776 < ((879473876364 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153335654141017252526064392105398120251643546702621620866305476810008593690155316796657506589415930624430131792234043644268790989162690261329988948900944724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS003G024082E2AtanPositive.lo) = N3.frac (879473876364) 1099511627776 := root129_rdn_cert (879473876364 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((879473876366 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131376103634502175819563675883958924440733932663304863806318939066955792038201066631661948594613784733626109772419952505612306892482130446173726093989282920703299642458111 rfl
  have hInt17 : (159968726504818822137142578781566912202258656981883229380148061778518889812298860859508189688427828952051210463885457276687182976924811986401606280406924942535032899214187 : Int) * 1099511627776 ≤ (879473876366 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68615595492941550491666969045510481770744258748383848002322092394484023037548398055725341592045764906757042742941841383561672221435794263688447741274717079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS003G024082E2AtanPositive.hi) = N3.frac (879473876366) 1099511627776 := root129_rup_cert (879473876366 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082E2AtanValue.lo = N3.frac (219868469091) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G024082E2AtanValue.hi = N3.frac (439736938183) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (879473876364 : Int) * 274877906944 = (219868469091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082E2AtanPositive.lo) = q11EdgeS003G024082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (879473876366 : Int) * 549755813888 = (439736938183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082E2AtanPositive.hi) = q11EdgeS003G024082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082E2 : EV := ⟨⟨((-361982839109 : Rat) / 1099511627776), ((-361982839107 : Rat) / 1099511627776)⟩, ⟨((-1583775283947 : Rat) / 2199023255552), ((-1583775283945 : Rat) / 2199023255552)⟩, ⟨((219868469091 : Rat) / 274877906944), ((439736938183 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G024082E2AtU_exact : edge q11EdgeS003G024082E2U q11EdgeS003G024082Y = q11EdgeS003G024082E2 := by
  refine q11Edge082_exact q11EdgeS003G024082E2U q11EdgeS003G024082Y q11EdgeS003G024082E2LogArgument q11EdgeS003G024082E2AtanArgument q11EdgeS003G024082E2LogValue q11EdgeS003G024082E2AtanValue q11EdgeS003G024082E2
    q11EdgeS003G024082E2LogArgument_exact q11EdgeS003G024082E2AtanArgument_exact q11EdgeS003G024082E2LogValue_exact q11EdgeS003G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E2U = N3.frac (1785328654839449633801) (5114720186568947245000) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (5114720186568947245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114720186568947244999 rfl
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (1785328654839449633801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785328654839449633801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082E2LogValue.lo = N3.frac (-1583775283947) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082E2LogValue.hi = N3.frac (-1583775283945) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1583775283947 : Int) * (2199023255552 : Int) = (-1583775283947 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) = N3.frac (-1583775283947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1583775283945 : Int) * (2199023255552 : Int) = (-1583775283945 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) = N3.frac (-1583775283945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082E2AtanValue.lo = N3.frac (219868469091) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G024082E2AtanValue.hi = N3.frac (439736938183) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1583775283947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3782798539499 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3782798539499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1785328654839449633801 : Int) * (-3782798539499 : Int) * (11247388635906379195609241354240000 : Int) = (-6753538628052384353071393184005699 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6753538628052384353071393184005699) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (219868469091 : Int) * (2196755592950464686642429952 : Int) = (595831398298993805486484375 : Int) * 1022944037313789449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.lo) = N3.frac (595831398298993805486484375) (2196755592950464686642429952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6753538628052384353071393184005699 : Int) * 2196755592950464686642429952 + (595831398298993805486484375 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (-3702881868761536068980593184005699 : Int) * 11247388635906379195609241354240000 * 2196755592950464686642429952 := rfl
  have hBridge57 : ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.lo)) = N3.frac (-3702881868761536068980593184005699) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1583775283945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3782798539497 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3782798539497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1785328654839449633801 : Int) * (-3782798539497 : Int) * (11247388635906379195609241354240000 : Int) = (-6753538628048813695761714284738097 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (-6753538628048813695761714284738097) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (439736938183 : Int) * (4393511185900929373284859904 : Int) = (1191662796600697555699296875 : Int) * 1022944037313789449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.hi) = N3.frac (1191662796600697555699296875) (4393511185900929373284859904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6753538628048813695761714284738097 : Int) * 4393511185900929373284859904 + (1191662796600697555699296875 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (-3702881868751027953171514284738097 : Int) * 11247388635906379195609241354240000 * 4393511185900929373284859904 := rfl
  have hBridge77 : ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.hi)) = N3.frac (-3702881868751027953171514284738097) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-361982839109 : Int) * 11247388635906379195609241354240000 ≤ (-3702881868761536068980593184005699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460512367976619665250399421464576 rfl
  have hInt80 : (-3702881868761536068980593184005699 : Int) * 1099511627776 < ((-361982839109 : Int)+1) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7786876267929759530358841932775423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.lo))) = N3.frac (-361982839109) 1099511627776 := root129_rdn_cert (-361982839109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-361982839107 : Int)-1) * 11247388635906379195609241354240000 < (-3702881868751027953171514284738097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3766919250169300242576567307337727 rfl
  have hInt84 : (-3702881868751027953171514284738097 : Int) * 1099511627776 ≤ (-361982839107 : Int) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7480469385737078953032674046902272 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.hi))) = N3.frac (-361982839107) 1099511627776 := root129_rup_cert (-361982839107 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082E2.g.lo = N3.frac (-361982839109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-361982839109 : Int) * 1099511627776 = (-361982839109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.lo))) = q11EdgeS003G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082E2.g.hi = N3.frac (-361982839107) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-361982839107 : Int) * 1099511627776 = (-361982839107 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E2AtanValue.hi))) = q11EdgeS003G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082E2.l.lo = N3.frac (-1583775283947) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1583775283947 : Int) * 2199023255552 = (-1583775283947 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.lo) = q11EdgeS003G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082E2.l.hi = N3.frac (-1583775283945) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1583775283945 : Int) * 2199023255552 = (-1583775283945 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E2LogValue.hi) = q11EdgeS003G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082E2.a.lo = N3.frac (219868469091) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (219868469091 : Int) * 274877906944 = (219868469091 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G024082E2AtanValue.lo = q11EdgeS003G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082E2.a.hi = N3.frac (439736938183) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (439736938183 : Int) * 549755813888 = (439736938183 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G024082E2AtanValue.hi = q11EdgeS003G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082E2_exact : edge (q11EdgeS003G024082X - 2) q11EdgeS003G024082Y = q11EdgeS003G024082E2 := by
  rw [q11EdgeS003G024082E2U_exact]
  exact q11EdgeS003G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
